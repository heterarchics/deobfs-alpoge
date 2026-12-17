import Proofs.lie_subalgebra_height
import Proofs.height_bound_field_extension

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.lie_algebra_height_and_submodule
open Matrix Complex NumberField matrix_quadratic_form_bounds matrix_quadratic_form_bounds.gaussian_sum_period_domain
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (lie_subalgebra_construction automorphic_data_structure_automorphic_equivariance_bounds minimal_height_height_bounds_and_theta_series_approximation scaling_factor_existence ht family_of_points quotient_ker_one_minus_sigma_mod_range)
open bilinear_form_shift_operator (commutant_of_J map_int_to_rat)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem height_bound_from_complex_to_number_field (h0 : quotient_ker_one_minus_sigma_mod_range) {κ : Type} [Fintype κ] {k : height_bounds_and_theta_series_approximation.vector_field_and_frame_conditions} [NumberField k] {x : κ → ℂ} (ne : x ≠ 0) {y : κ × κ → k}
    (hy : ∀ i, (y i : ℂ) = scaling_factor_existence x i) : 0 ≤ ht y ∧ minimal_height_height_bounds_and_theta_series_approximation (scaling_factor_existence x) ≤ 2 * Fintype.card (κ × κ) * ht y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ne
  refine ⟨(Real.sInf_nonneg fun t h => ((h0.1 _ x).1 t h).2).trans ((h0.1 _ x).2.2.2 k y ne hy).1,
    ((h0.1 _ (scaling_factor_existence x)).2.2.2 k (fun p => y p.1 / y p.2) (Function.ne_iff.2 ⟨(i, i), div_ne_zero hi hi⟩) fun p => by
      rw [IntermediateField.coe_div, hy, hy]; rfl).1.trans ?_⟩
  rw [ht, ht, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ((Finset.sum_le_sum (g := fun p => Height.logHeight₁ (y p.1) + Height.logHeight₁ (y p.2))
    fun p _ => ?_).trans_eq ?_) (Nat.cast_nonneg _)
  · rw [div_eq_mul_inv, ← Height.logHeight₁_inv (y p.2)]
    exact Height.logHeight₁_mul_le _ _
  · rw [Fintype.sum_prod_type]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    ring

theorem existence_of_bounding_constant_lie_algebra_height_and_submodule (h0 : quotient_ker_one_minus_sigma_mod_range) (h1 : main_conjugation_result) {M : ℕ} {𝒯} (graded_alg_hom_iterated : main_structural_conditions_theta_series_lie_algebra g r M 𝒯) : ∃ a : ℕ, ∀ (T : triplet_structure (g + r)) (k : height_bounds_and_theta_series_approximation.vector_field_and_frame_conditions) [NumberField k]
    y (γ : multiplicative_submultiplicative (g + r)) (X : ℕ), family_of_points M T k y → fixes_low_vectors γ → multiplicative_action_instance γ.1 T ∈ extended_siegel_domain g r → Module.finrank ℚ k + ht y ≤ X →
      0 ≤ ht y ∧ ∃ k', good_field_condition M (multiplicative_action_instance γ.1 T) k' (a * X : ℕ) := by
  obtain ⟨e, e0, monomial_to_poly⟩ := graded_alg_hom_iterated.mono
  refine ⟨e + 2 * Fintype.card (coefficient_sum_type g r M × coefficient_sum_type g r M), fun T k _ y γ X ⟨hT, conditional_vector_map, hy⟩ hγ hT' hX => ?_⟩
  obtain ⟨π, ζ, integer_matrix_one, -, monomial_to_poly⟩ := monomial_to_poly γ hγ
  obtain ⟨s, -, monomial_to_poly⟩ := monomial_to_poly T hT
  replace monomial_to_poly : ∀ i, ∃ j, co M (multiplicative_action_instance γ.1 T) i = s * ζ j * co M T j := fun i =>
    ⟨(i.1, (π i.1).symm i.2), by rw [← monomial_to_poly, Equiv.apply_symm_apply]⟩
  choose ρ monomial_to_poly using monomial_to_poly
  obtain ⟨c, hc⟩ := (graded_alg_hom_iterated.off _ hT').2 none
  have n1 := mul_ne_zero_iff.1 (monomial_to_poly _ ▸ hc)
  have ne : co M T ≠ 0 := Function.ne_iff.2 ⟨_, n1.2⟩
  have q : ∀ i j, co M (multiplicative_action_instance γ.1 T) i / co M (multiplicative_action_instance γ.1 T) j = ζ (ρ i) / ζ (ρ j) * scaling_factor_existence (co M T) (ρ i, ρ j) := fun i j => by
    rw [monomial_to_poly, monomial_to_poly, mul_assoc, mul_assoc, mul_div_mul_left _ _ (left_ne_zero_of_mul n1.1), mul_div_mul_comm, scaling_factor_existence]
  obtain ⟨k', _, le, hz, d⟩ := root_adjoin_finite_extension_bound k e0
  have : NeZero e := ⟨e0.ne'⟩
  have twist_unit : ∀ j, ζ j ∈ k' := fun j => by
    obtain ⟨i, -, h⟩ := (primitive_root_exp_one_over_n e0).eq_pow_of_pow_eq_one (integer_matrix_one j)
    exact h ▸ pow_mem hz i
  have rk : triangular_group_structure k (co M T) := fun i j => (show _ = co M T i / co M T j from hy (i, j)) ▸ (y (i, j)).2
  obtain ⟨y0_in_domain_X, b⟩ := height_bound_from_complex_to_number_field h0 ne hy
  have k_leq_R_bound := ((h1.1 _ _ (scaling_factor_existence (co M (multiplicative_action_instance γ.1 T))) _ 0 (le_of_factored_as_root_of_unity_times fun p => ⟨_, e, _, e0.ne', by
    rw [div_pow, integer_matrix_one, integer_matrix_one, div_one], q p.1 p.2⟩)).2 (linear_form_nonzero_image h0 rk ne) (Function.ne_iff.2 ⟨((none, c), (none, c)),
      div_ne_zero hc hc⟩)).2
  replace d : (Module.finrank ℚ k' : ℝ) ≤ e * Module.finrank ℚ k := by exact_mod_cast d
  refine ⟨y0_in_domain_X, k', hT', inferInstance, le conditional_vector_map, fun i j => q i j ▸ mul_mem (div_mem (twist_unit _) (twist_unit _)) (le (rk _ _)), ?_⟩
  push_cast at k_leq_R_bound ⊢
  have p1 := Nat.cast_nonneg (α := ℝ) e
  have p2 := Nat.cast_nonneg (α := ℝ) (Fintype.card (coefficient_sum_type g r M × coefficient_sum_type g r M))
  have two_pow_le_ack_three := Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k)
  clear * - p1 p2 two_pow_le_ack_three b k_leq_R_bound d y0_in_domain_X hX
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hX p1, mul_le_mul_of_nonneg_left hX p2, mul_nonneg p1 y0_in_domain_X,
    mul_nonneg p2 y0_in_domain_X, mul_nonneg p1 two_pow_le_ack_three, mul_nonneg p2 two_pow_le_ack_three]

theorem matrix_product_entry_bound_lie_algebra_height_and_submodule {p q : theta_series_lie_algebra.is_product_function g r ℝ} {a b : ℝ} (hp : ∀ i j, |p i j| ≤ a) (hq : ∀ i j, |q i j| ≤ b) (i j : Fin r) :
    |(pᵀ * J (Fin g) ℝ * q) i j| ≤ Fintype.card (fin_g_coproduct g) ^ 2 * (a * b) :=
  (dot_product_bound_lie_algebra_height_and_submodule (f := (pᵀ * J (Fin g) ℝ) i) (fun l => dot_product_bound_lie_algebra_height_and_submodule (f := pᵀ i) (g := fun m => J (Fin g) ℝ m l) (b := 1)
    (fun m => hp m i) fun m => by
      rcases l with l | l <;> rcases m with m | m <;> simp [J, one_apply] <;> split_ifs <;> simp)
    fun l => hq l j).trans_eq (by ring)

theorem real_part_of_transformed_matrix_bound {c : ℝ} {T : triplet_structure (g + r)} (h : bounded_element_condition c T) {q p : ℕ} (q0 : 0 < q) {v : theta_series_lie_algebra.is_product_function g r ℤ} (boolean_component_weight : ∀ i j, |v i j| ≤ p)
    (i j : Fin r) : |(Q_a_le_J T (scale_integer_matrix q v) i j).re| ≤ (1 + Fintype.card (fin_g_coproduct g) ^ 2 * p : ℕ) := by
  have b : ∀ i j, |map_to_real_x (scale_integer_matrix q v) i j| ≤ p := fun i j => by
    rw [show map_to_real_x (scale_integer_matrix q v) i j = (q : ℝ)⁻¹ * v i j by simp [map_to_real_x, scale_integer_matrix], abs_mul, abs_inv, Nat.abs_cast]
    exact (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ (by exact_mod_cast q0))).trans
      (by exact_mod_cast boolean_component_weight i j)
  have a1 := abs_le.1 (matrix_product_entry_bound_lie_algebra_height_and_submodule b h.2.2.1 i j)
  have a2 := abs_le.1 (matrix_product_entry_bound_lie_algebra_height_and_submodule h.2.2.1 b i j)
  have a3 := abs_le.1 (h.2.2.2 i j)
  rw [show (Q_a_le_J T (scale_integer_matrix q v) i j).re = (at_5 T i j).re + 2⁻¹ * (((abs_ev T)ᵀ * J (Fin g) ℝ * map_to_real_x (scale_integer_matrix q v)) i j -
    ((map_to_real_x (scale_integer_matrix q v))ᵀ * J (Fin g) ℝ * abs_ev T) i j) from rfl, abs_le]
  push_cast
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]

theorem submodule_covering_from_real_bound {U : Submodule ℚ (matrix_over g ℚ)} {X : ℝ} {Y : ℕ} (h : bilinear_form_shift_operator.choice_admissibility (U : Set (matrix_over g ℚ)) X) (le : X ≤ Y) : bounded_rational_submodule U Y :=
  fun _ hx => Submodule.span_mono (fun _ h => And.intro h.1 (h.2.imp fun _ h =>
    And.intro (fun i j => by exact_mod_cast (h.2 i j).trans le) h.1.symm)) (h hx)

theorem submodule_property_transfer (x : Ext) {γ : multiplicative_submultiplicative (g + r)} (hγ : fixes_low_vectors γ) {T : triplet_structure (g + r)} (hT : T ∈ extended_siegel_domain g r) {N : ℕ}
    (h : bounded_rational_submodule (lie_subalgebra_construction ⊥ (multiplicative_action_instance γ.1 T)).toSubmodule N) : spectral_gap_data (lie_subalgebra_construction ⊥ T) N := by
  obtain ⟨f, -, -, ⟨-, double_poly_map, -, -, transfer_integral_closure, galois_analytic_div, -⟩, -⟩ := x
  have of_symm_c := ((double_poly_map g r).2.2.1 γ hγ).1
  have u := SymplecticGroup.symplectic_det of_symm_c.1
  have c := normalizer_interaction transfer_integral_closure galois_analytic_div of_symm_c ((galois_analytic_div g r _ of_symm_c).2.2.1 ⊥ T hT)
  rw [← (f.hL2 _).1] at c
  refine ((galois_analytic_div g r _ (galois_analytic_div g r _ of_symm_c).1).2.2.2 (lie_subalgebra_construction ⊥ (multiplicative_action_instance γ.1 T)) _ fun A => ?_).1 γ⁻¹ (inv_eq_left_inv (by
    rw [← gaussian_sum_period_domain.T.int_to_rat_mul, ← Submonoid.coe_mul, inv_mul_cancel]; exact gaussian_sum_period_domain.T.ring_hom_one_matrix_quadratic_form_bounds_2)) N ⟨1, fun j => one_mulVec _,
      h.trans (Submodule.span_mono fun A h => And.intro h.1 (h.2.imp fun B h => And.intro h.1 ?_))⟩
  · refine Iff.trans ?_ (c _).symm
    simp only [nonsing_inv_nonsing_inv _ u, mul_assoc, mul_nonsing_inv_cancel_left _ _ u, mul_nonsing_inv _ u, mul_one]
    rfl
  · rw [inv_one, show omega_is_good (1 : multiplicative_submultiplicative (g + r)).1 = 1 from gaussian_sum_period_domain.T.ring_hom_one_matrix_quadratic_form_bounds_2, one_mul, mul_one]
    exact h.2

theorem ext_hypotheses_imply_nilpotency_bound : ext_implies_lie_algebra_height_and_submodule_9 := by
  intro x h0 h1 replicate_row_bounded beta c2 ext_element_satisfies_normalizer_membership ext_lie_algebra_height_and_submodule lie_submodule_bound_2 psi_alpha g
  have f := x.fr
  obtain ⟨m1, double_poly_map, ad_J_is_idempotent_cubed, -, transfer_integral_closure, galois_analytic_div, -⟩ := x.weight_div_mul_left
  obtain ⟨c, c0, red⟩ := f.torus_shift_covering g
  refine inf_closed_under_implication (and_of_null_sets (and_of_null_sets (psi_alpha g c c0) (beta g)) (x.b.2.2.2.1 g)) ?_
  rintro M - ⟨⟨psi_alpha, beta⟩, c', 𝒯, h_mu_property⟩ r
  obtain ⟨a, pr⟩ := existence_of_bounding_constant_lie_algebra_height_and_submodule h0 h1 (x.b.2.2.2.2.1 g r M c' 𝒯 h_mu_property)
  obtain ⟨e₁, psi_alpha⟩ := psi_alpha r
  obtain ⟨e₂, c2⟩ := c2 g r
  obtain ⟨e₃, beta⟩ := beta r
  obtain ⟨e₄, replicate_row_bounded⟩ := replicate_row_bounded (r * r)
  obtain ⟨e₅, lie_submodule_bound_2⟩ := lie_submodule_bound_2 g r
  obtain ⟨p, hp⟩ : ∃ p : ℕ → ℕ, p = fun x => (a * x + 2) ^ e₁ := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ → ℕ, Y = fun x => (p x + 2) ^ e₂ + p x := ⟨_, rfl⟩
  obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds⟩ : ∃ Z : ℕ → ℕ, Z = fun x => a * x * (a * x * (Y x + 2) ^ e₃) ^ Fintype.card (Fin (r * r)) +
    (Y x + 2) ^ e₃ * (a * x + 1) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℕ → ℕ, W = fun x => (Z x + 2) ^ e₄ + (Y x + 2) ^ e₃ + p x + (1 + Fintype.card (fin_g_coproduct g) ^ 2 * p x) :=
    ⟨_, rfl⟩
  obtain ⟨e, he⟩ := polynomial_growth_bound_matrix_dominated_growth.exp_action_on_X (f := fun x => ((W x + 2) ^ e₂ + p x + 2) ^ e₅) (by subst hW one_point_weighted_sum_probabilistic_independence_bounds hY hp; fun_prop)
  refine ⟨e, fun T k _ y hy => ?_⟩
  obtain ⟨γ, hγ, hr⟩ := (ad_J_is_idempotent_cubed g r).2.2.2.2.2.2 c red T hy.1
  obtain ⟨y0_in_domain_X, k', hk⟩ := pr T k y γ _ hy hγ hr.1 (Nat.le_ceil _)
  refine ⟨_, submodule_property_transfer x hγ hy.1 ?_, he _ (by positivity)⟩
  clear he pr y0_in_domain_X h_mu_property red hγ
  generalize ⌈Module.finrank ℚ k + ht y⌉₊ = X at hk ⊢
  generalize multiplicative_action_instance γ.1 T = T' at hr hk ⊢
  clear hy y T γ
  replace hp := congrFun hp X
  replace hY := congrFun hY X
  replace one_point_weighted_sum_probabilistic_independence_bounds := congrFun one_point_weighted_sum_probabilistic_independence_bounds X
  replace hW := congrFun hW X
  beta_reduce at hp hY one_point_weighted_sum_probabilistic_independence_bounds hW
  generalize p X = p at *
  generalize Y X = Y at *
  generalize Z X = Z at *
  generalize W X = W at *
  generalize a * X = X at *
  obtain ⟨𝔩, q, v₀, U, hl, s1', s2, q0, bound_iterated, k_leq_R_bound, card_le_two_pow_T, mU⟩ := psi_alpha T' k' X hr hk
  clear psi_alpha
  rw [← hp] at bound_iterated card_le_two_pow_T
  replace k_leq_R_bound : ∀ i j, |v₀ i j| ≤ p := fun i j => (k_leq_R_bound i j).trans_eq (by exact_mod_cast hp.symm)
  have complex_coeq_id : ((X : ℝ) + 2) ^ e₁ ≤ ((W + 2) ^ e₂ + p : ℕ) := by exact_mod_cast hp.ge.trans (Nat.le_add_left p _)
  obtain ⟨χ, hχ, c2⟩ := c2 U p card_le_two_pow_T
  obtain ⟨n, n0, ball_norm_equivalence, beta⟩ := beta T' k' X Y q v₀ U hk q0 (by omega) (bound_matrix_monotone card_le_two_pow_T (by omega))
    (complex_matrix_map_commutes_with_star f.analytic_coord_subalg hr.2.1.1 mU.1) mU.2.1
  replace beta := fun l => beta (χ l) (hχ l).1 fun i j => ((hχ l).2 i j).trans (by
    exact_mod_cast (hY ▸ Nat.le_add_right _ p : (p + 2) ^ e₂ ≤ Y))
  have := hk.2.1
  have dX : Module.finrank ℚ k' ≤ X := Nat.cast_le.1 hk.2.2.2.2.1
  obtain ⟨K, _, -, iterated_shift_composition, hK⟩ := simultaneous_field_extension k' (b := X * (Y + 2) ^ e₃)
    (P := fun l K => ex (n * ((χ l).map Int.cast * Q_a_le_J T' (scale_integer_matrix q v₀)).trace) ∈ K) fun l => (beta l).imp fun K h =>
      ⟨h.1, h.2.2.1.trans (Nat.mul_le_mul_right _ dX), fun _ le => le h.2.2.2.1⟩
  have : NumberField K := {}
  have R := replicate_row_bounded K Z _ (Nat.cast_le.2 (iterated_shift_composition.trans ((Nat.mul_le_mul_right _ dX).trans (by omega)))) fun l => ⟨hK l,
    (beta l).elim fun _ h => h.2.2.2.2.trans ((mul_le_mul_of_nonneg_left (add_le_add_left hk.2.2.2.2.2 1)
      (by positivity)).trans (by exact_mod_cast (by omega : (Y + 2) ^ e₃ * (X + 1) ≤ Z)))⟩
  clear beta replicate_row_bounded hK iterated_shift_composition
  obtain ⟨q', s₀, L, q_bracket_bound, d1, d2, d3, left_mul_end⟩ := c2 (Q_a_le_J T' (scale_integer_matrix q v₀)) W n n0 (by omega) (((ad_J_is_idempotent_cubed g r).1 T' hr.1).2.1.add
    ((((m1 g r).1 ℝ 0 0 0 0 0 _ _ 0 0).2.2.2.1.smul _).map _)) (by omega)
    (fun i j => (real_part_of_transformed_matrix_bound hr q0 k_leq_R_bound i j).trans (Nat.cast_le.2 (by omega)))
    (R.mono (by exact_mod_cast (by omega : (Z + 2) ^ e₄ ≤ W)))
  clear c2 R
  have A2 := ext_lie_algebra_height_and_submodule g r _ 𝔩 U L hl ⟨((f.analytic_coord_subalg g).2.2.2.2 _ hr.2.1.1).1.2.1, left_mul_end.2.1, mU.1, left_mul_end.2.2.1⟩
  obtain ⟨𝔢, h_submodule_eq⟩ : ∃ 𝔢 : Submodule ℚ (matrix_over g ℚ), (𝔢 : Set (matrix_over g ℚ)) = commutant_of_J (-cast_to_complex (delta_i T')) :=
    ⟨Subalgebra.toSubmodule (Subalgebra.centralizer ℚ (approx_star (matrix_quadratic_form_bounds.minimal_sub_object (delta_i T')))), Set.ext fun a => (centralizer_commutation_characterization f hr.2.1.1 a).symm⟩
  rw [← h_submodule_eq] at A2 s2
  refine lie_submodule_bound_2 𝔩.toSubmodule 𝔢 U L _ q q' v₀ s₀ _ (submodule_covering_from_real_bound s1' complex_coeq_id) (submodule_covering_from_real_bound s2 complex_coeq_id) (bound_matrix_monotone card_le_two_pow_T (by omega))
    (bound_matrix_monotone d3 (by omega)) q0 (by omega) q_bracket_bound (by omega) (fun i j => (k_leq_R_bound i j).trans (by exact_mod_cast Nat.le_add_left _ _))
    (fun i j => (d2 i j).trans (by exact_mod_cast Nat.le_add_right _ _)) (Matrix.ext fun i j => ?_) fun A => ?_
  · simpa [scale_integer_matrix, q_bracket_bound.ne'] using left_mul_end.1.apply i j
  · rw [lie_subalgebra_construction, ext_orthogonal_bound m1]
    exact (normalizer_interaction transfer_integral_closure galois_analytic_div (conjugation_preserves_property_lie_algebra_height_and_submodule double_poly_map _ left_mul_end.1) (ext_element_satisfies_normalizer_membership g r T' hr.1 _ U _ L mU left_mul_end) A).trans (A2 _)

end theta_series_lie_algebra.lie_algebra_height_and_submodule
