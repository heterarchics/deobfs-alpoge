module
public import Proofs.galois_twist_approximation
public import Proofs.norm_coverage_condition
public import Proofs.galois_approximation_props
public import Proofs.swap_weight_decomposition
public import Proofs.dyadic_ratio_bounds
public import Proofs.gluon_element_bounds
public import Proofs.product_entropy_diameter
public import Proofs.locality_bilinear_evaluation
public import Proofs.weighted_sum_injective_bound
public import Proofs.independent_family_pair
public import Proofs.log_product_decay_bounds
public import Proofs.lattice_projection_approx
public import Proofs.bounded_solution_family
public import Proofs.vojta_integral_functional
public import Proofs.field_sieve_invariants
public import Proofs.teichmuller_map_properties
public import Proofs.event_probability_bounds
public import Proofs.continuous_lub_embedding
public import Proofs.coordinate_dependence_reindex

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace monotone_norm_bounds

variable {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {c c' : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp]
  {N : ℕ} [NeZero N] {algebraic_closure_Q_in_C : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)]

def mono (signed_divisors : structured_data w sc g c σ₀ σ₁ witt_vector_root_data hp_decomp N algebraic_closure_Q_in_C) (h : c' ≤ c) (beta_in_t : 1 ≤ g.β * sc.T) :
    structured_data w sc g c' σ₀ σ₁ witt_vector_root_data hp_decomp N algebraic_closure_Q_in_C :=
  { signed_divisors with
    h_galois_bound_2 := fun γ => ⟨by
        have h1 : (g.β * sc.T) ^ c' ≤ (g.β * sc.T) ^ c := pow_le_pow_right₀ beta_in_t h
        have h2 := (signed_divisors.h_galois_bound_2 γ).1
        rcases le_or_gt 0 (sc.Y ^ sc.n) with hY | hY
        · exact (mul_le_mul_of_nonneg_left h1 hY).trans h2
        · nlinarith [Nat.cast_nonneg (α := ℝ) (algebraic_closure_Q_in_C γ), pow_nonneg (zero_le_one.trans beta_in_t) c'], (signed_divisors.h_galois_bound_2 γ).2⟩
    h_galois_bound_3 := ⟨(mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [sc.sc_T_lower_bound]) h)
        (Nat.cast_nonneg _)).trans signed_divisors.h_galois_bound_3.1, signed_divisors.h_galois_bound_3.2⟩ }

def mono_finset_transfer (signed_divisors : structured_data w sc g c σ₀ σ₁ witt_vector_root_data hp_decomp N algebraic_closure_Q_in_C) (h : c' ≤ c) (beta_in_t : 1 ≤ g.β * sc.T)
    {F : Finset (𝓞 L)} (linear_recurrence_and_polynomial_bounds : main_construction_data_field_galois_approximation (mono signed_divisors h beta_in_t) F) : main_construction_data_field_galois_approximation signed_divisors F :=
  { linear_recurrence_and_polynomial_bounds with }

theorem norm_smul_nnreal (W : admissible_structure_entropy_decomposition_determinant L) (g : equiv_relabeling_as_monodromy_matrix) (y : W.M.F) : p_adic_norm_formula (g • y) = p_adic_norm_formula y := by
  have h := admissible_structure_entropy_decomposition_determinant.invariant_under_group_action_admissible_group_action_3 (A := W) g y y
  rw [normed_smul_metric_space.norm_sq_eq_sq_norm, normed_smul_metric_space.norm_sq_eq_sq_norm, ← admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def] at h
  exact (pow_left_inj₀ (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _) (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _) two_ne_zero).1 h

theorem bound_monotone_upper_monotone_norm_bounds {g : Parameters} {ν : Type} {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {x y : ν} {τ : L ≃ₐ[ℚ] L}
    {lo hi hi' : ℝ} (h : is_trivial_section (g := g) a x y τ lo hi) (hh : hi ≤ hi') : is_trivial_section (g := g) a x y τ lo hi' := by
  obtain ⟨A, B, h1, h2, h3, h4, hD⟩ := h
  exact ⟨A, B, h1, h2, h3, h4, fun i => ⟨(hD i).1, (hD i).2.1, (hD i).2.2.1, fun kernel_nonzero =>
    ⟨((hD i).2.2.2 kernel_nonzero).1, ((hD i).2.2.2 kernel_nonzero).2.trans hh⟩⟩⟩

end monotone_norm_bounds

set_option maxHeartbeats 800000 in
theorem teichmuller_downward (hH : uniform_nonempty_property L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters) (r_val : ℝ) (σ : L ≃ₐ[ℚ] L) (p : transcendental_witness L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (algebraic_closure_Q_in_C : ν → ℕ) [∀ γ, NeZero (algebraic_closure_Q_in_C γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (delta_mul_preserves_relation : ℝ) (Λ : w.compatible_family_truncated_gauge_approximation sc ν algebraic_closure_Q_in_C a delta_mul_preserves_relation), delta_mul_preserves_relation ≤ (sc.T ^ 5)⁻¹ →
      K.bounded_family_condition algebraic_closure_Q_in_C a → (Fintype.card ν : ℝ) ≤ r_val ^ 4 →
    ∀ X : ∀ γ, saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ), proper_analytic_action_data (fun o γ => X γ o) → p_adic_norm_formula (Λ.scaled_y0 X) ^ 2 ≤ r_val ^ 6 →
    ∀ (x y : ν) (lo hi lam : ℝ), x ≠ y → σ ≠ 1 → r_val ^ 39 ≤ g.β → is_trivial_section (g := g) a x y σ lo hi → g.β ≤ lo →
      hi ≤ lam → 0 ≤ lam → K.good_norm_condition (algebraic_closure_Q_in_C y) → (algebraic_closure_Q_in_C y : ℝ) * K.Γ ≤ algebraic_closure_Q_in_C x → (Fintype.card w.D : ℝ) * Real.log (algebraic_closure_Q_in_C x) ≤ r_val →
    ∀ (pos : κ → ν), Function.Injective pos → ∀ α₀ : κ, pos α₀ = x → y ∉ Set.range pos →
    ∀ s : κ → ℝ≥0, (∀ α, (s α : ℝ) ≤ g.β * r_val) →
      (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).b (Λ.scaled_y0 X) (eval_composed_map w p X pos s) ≤
        (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).b (Λ.scaled_y0 X) (eval_composed_map w p X (Function.update pos α₀ y) s) +
          16 * Real.log (g.β * r_val ^ 61) * lam + g.β * r_val ^ (-50 : ℤ) := by

  obtain ⟨cs, hcs⟩ := existence_bounded_solution_family hH
  refine ⟨max 1000 cs, le_max_left _ _, ?_⟩
  intro c hc cF hcF w sc g r_val σ p κ _ _ K ν _ _ algebraic_closure_Q_in_C _ a delta_mul_preserves_relation Λ h_special_eigvec_2 hK hν X hX hΦ x y lo hi lam hxy hσ hβ h_shift_result_2
    hlo hhi is_homogeneous_2 depth_bound_hypothesis hQ h_log_eq pos hpos α₀ hα₀ hy s hs
  classical
  have h_c_ge_1000 : 1000 ≤ c := le_trans (le_max_left _ _) hc
  have h_card_bound_35 : cs ≤ c := le_trans (le_max_right _ _) hc
  have jacobian_u_bound_exp := K.jacobian_u_bound_exp
  have h_hundred_le := K.h_lower_bound_17
  have h_one_le_9 : (1 : ℝ) ≤ r_val := by linarith
  have h_indep_family_2 := K.T_eq
  have analytic_approx_3 : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have h_bound_114 : sc.T ^ c ≤ g.β := jacobian_u_bound_exp.1.2.2.2.1
  have h_tau_fixed_2 : g.β⁻¹ ≤ sc.τ := jacobian_u_bound_exp.1.1.2
  have one_le_exp_beta : 1 ≤ g.β := (one_le_pow₀ analytic_approx_3).trans h_bound_114
  have h_product_ge_one : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le one_le_exp_beta analytic_approx_3
  have h_det_unit : ∀ γ, proper_analytic_action_data (X γ) := (indep_pi_iff.1 hX).1
  have hXY : proper_analytic_action_data (pair_height_add (X x) (X y)) := independent_family_pair_2.independent_family_pair X hX hxy
  have moller_column_decomposition : 1 ≤ Fintype.card w.D := by
    haveI : Nonempty w.D := (w.ext_galois_basis 1).index_nonempty
    exact Fintype.card_pos
  have hP2 : 2 ≤ prime_ideal_degree p := p.1.P.2.two_le
  have hP1 : (1 : ℝ) ≤ prime_ideal_degree p := by exact_mod_cast (by omega : 1 ≤ prime_ideal_degree p)
  have h_divides_2 : (prime_ideal_degree p : ℝ) ^ Fintype.card w.D ≤ r_val := K.valuation_nonneg_pow_valuation_int_part_algebraic_laws
  have wronskian_vanishing_membership : (prime_ideal_degree p : ℝ) ≤ r_val := (le_self_pow₀ hP1 (by omega)).trans h_divides_2
  have h_moller_2 : (Fintype.card w.D : ℝ) ≤ r_val := by
    have h1 : (Fintype.card w.D : ℝ) ≤ 2 ^ Fintype.card w.D := by exact_mod_cast Nat.lt_two_pow_self.le
    have h2 : (2 : ℝ) ^ Fintype.card w.D ≤ (prime_ideal_degree p : ℝ) ^ Fintype.card w.D :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hP2) _
    linarith
  have h_congruence_subgroup : (g.β * r_val) ^ 3 ≤ (K.Γ : ℝ) := K.cubic_bound_8
  obtain ⟨y_ne_zero, h_y_property_2, -, h_remaining_25⟩ := depth_bound_hypothesis
  have gamma_squared_bound : (K.Γ : ℝ) ^ 2 ≤ algebraic_closure_Q_in_C y := by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero y_ne_zero) h_y_property_2
  have h_beta_le_k : g.β ≤ K.Γ := by
    have h1 : g.β ≤ g.β * r_val := le_mul_of_one_le_right (by linarith) h_one_le_9
    have h2 : g.β * r_val ≤ (g.β * r_val) ^ 3 := le_self_pow₀ (by nlinarith) (by norm_num)
    linarith
  have h_gamma_exists : (1 : ℝ) ≤ K.Γ := one_le_exp_beta.trans h_beta_le_k
  have h_gamma_le_sq : (K.Γ : ℝ) ≤ (K.Γ : ℝ) ^ 2 := le_self_pow₀ h_gamma_exists (by norm_num)
  have log_beta_bound : Real.log g.β ≤ sc.T := by
    have hy1 : (1 : ℝ) ≤ algebraic_closure_Q_in_C y := by linarith
    have h1 : Real.log g.β ≤ Real.log (algebraic_closure_Q_in_C y) := Real.log_le_log (by linarith) (by linarith)
    have h2 : Real.log (algebraic_closure_Q_in_C y) ≤ (Fintype.card w.D : ℝ) * Real.log (algebraic_closure_Q_in_C y) :=
      le_mul_of_one_le_left (Real.log_nonneg hy1) (by exact_mod_cast moller_column_decomposition)
    have h3 : r_val ≤ sc.T := by rw [h_indep_family_2]; exact le_self_pow₀ h_one_le_9 (by norm_num)
    linarith
  have one_minus_eps_commutes_with_ad : (algebraic_closure_Q_in_C y : ℝ) * sc.T ^ c ≤ algebraic_closure_Q_in_C x := by
    have : (algebraic_closure_Q_in_C y : ℝ) * sc.T ^ c ≤ algebraic_closure_Q_in_C y * K.Γ := mul_le_mul_of_nonneg_left (h_bound_114.trans h_beta_le_k) (Nat.cast_nonneg _)
    linarith
  have h_deriv_approx : prime_ideal_degree p ∣ algebraic_closure_Q_in_C y := by
    obtain ⟨k, hk⟩ := K.h_gamma_pow
    have transition_matrix_existence : k ≠ 0 := by
      rintro rfl
      have h1 : (K.Γ : ℝ) = 1 := by rw [hk]; simp
      have h2 : (100 : ℝ) ≤ g.β * r_val := by nlinarith
      have h3 := pow_le_pow_left₀ (by norm_num) h2 3
      norm_num at h3
      linarith
    exact ((dvd_pow_self _ transition_matrix_existence).trans (hk ▸ dvd_pow_self _ two_ne_zero)).trans h_y_property_2
  have consistency_condition_masking : g.β ≤ g.β * sc.T ^ 2 := le_mul_of_one_le_right (by linarith) (one_le_pow₀ analytic_approx_3)
  obtain ⟨signed_divisors, h_weighted_bound_5⟩ := swap_decomposition_construction.swap_construction K hcF (by omega) hK (by linarith) hX hxy one_minus_eps_commutes_with_ad σ le_rfl consistency_condition_masking
    (swap_decomposition_construction.ordering_from_gap_condition h_shift_result_2) (swap_decomposition_construction.gap_bound_from_condition h_shift_result_2 analytic_approx_3 hlo le_rfl (Or.inr rfl)) (swap_decomposition_construction.equality_away_from_tau h_shift_result_2)
  have h_multiplicity_bound := h_weighted_bound_5
  obtain ⟨h_germ_lin_indep, h_witness_46, h_dvd_div, -, -, hSU, -, -⟩ := h_multiplicity_bound
  let linear_recurrence_and_polynomial_bounds : main_construction_data_field_galois_approximation signed_divisors ∅ := monotone_norm_bounds.mono_finset_transfer signed_divisors h_card_bound_35 h_product_ge_one
    (hcs w sc g (main_construction_data_additive_combinatorics_sieve.full_approximation_property_field_sieve_construction.mono w h_card_bound_35 jacobian_u_bound_exp) _ Unit _ _ _ _ (monotone_norm_bounds.mono signed_divisors h_card_bound_35 h_product_ge_one) ∅ (by simp)).some
  choose G wronskian_valuation_bounds term_vzvylp field_descent_to_valuation using fun u : ℤ => gluon_element_construction.exists_gluon_element w X hX hxy u
  let sh : ℤ → saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C x) := fun u => w.elementary_row_map 1 (X x) (fun o => (u : 𝓞 L) * w.twisted_module_map 1 (X y) o)
  let upper_unipotent_map : ℤ → ∀ γ, saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ) := fun u => Function.update X x (sh u)
  have hGX : ∀ u γ, loc_action (G u) (X γ) = upper_unipotent_map u γ := by
    intro u γ
    by_cases h : γ = x
    · cases h; simp [upper_unipotent_map, sh, wronskian_valuation_bounds u]
    · simp [upper_unipotent_map, Function.update_of_ne h, (field_descent_to_valuation u γ h).1]
  have hxs : ∀ u, G u • Λ.scaled_y0 X = Λ.scaled_y0 (upper_unipotent_map u) := fun u => gluon_element_construction.m_smul_in_image Λ X (upper_unipotent_map u) h_det_unit (G u) (hGX u)
  let xs : ℕ → w.W.M.F := fun u => Λ.scaled_y0 (upper_unipotent_map u)
  have h_phi_in_subalg : p_adic_norm_formula (Λ.scaled_y0 X) ≤ r_val ^ 3 := by
    have reduction_coordinate_height_dichotomy : p_adic_norm_formula (Λ.scaled_y0 X) ^ 2 ≤ (r_val ^ 3) ^ 2 := by rw [← pow_mul]; exact hΦ
    exact (pow_le_pow_iff_left₀ (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _) (by positivity) two_ne_zero).1 reduction_coordinate_height_dichotomy
  have hxn : ∀ u, p_adic_norm_formula (xs u) ≤ r_val ^ 3 := fun u => by
    show p_adic_norm_formula (Λ.scaled_y0 (upper_unipotent_map u)) ≤ _
    rw [← hxs u, monotone_norm_bounds.norm_smul_nnreal]; exact h_phi_in_subalg
  have hunif : ∀ u, proper_analytic_action_data (sh u) := fun u => by show proper_analytic_action_data (w.elementary_row_map 1 (X x) _); rw [← wronskian_valuation_bounds u]; exact (h_det_unit x).loc_action _
  have h_bool_weight : ∀ u : ℕ, signed_divisors.τ • ((u : ℤ) : 𝓞 L) = ((u : ℤ) : 𝓞 L) := fun u =>
    map_intCast (MulSemiringAction.toRingHom _ (𝓞 L) signed_divisors.τ) (u : ℤ)
  have last_component_5 : ∀ u : ℕ, (u : ℝ) ≤ 8 * prime_ideal_degree p * g.β * sc.T ^ 2 →
      dist (((linear_recurrence_and_polynomial_bounds.k : ℝ≥0))⁻¹ • (linear_recurrence_and_polynomial_bounds.D.prime_power_vanishing.box_sum_over_finite_set (((u : 𝓞 L) : L), 1)).is_rat_of) (signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • xs u) ≤
        g.β / sc.T ^ 9 := by
    intro u hu
    have hoff : ∀ v, signed_divisors.τ • ((u : ℤ) : 𝓞 L) ≠ ((linear_recurrence_and_polynomial_bounds.cN v : ℤ) : 𝓞 L) := by
      intro v; rw [h_bool_weight]; intro h
      have h1 := (linear_recurrence_and_polynomial_bounds.h_cn_range v).2
      have h' : (u : ℤ) = linear_recurrence_and_polynomial_bounds.cN v := by exact_mod_cast h
      omega
    have hh : Real.log (1 + NumberField.house ((((u : ℤ) : 𝓞 L)) : L)) ≤ sc.T ^ 2 := by
      have e : ((((u : ℤ) : 𝓞 L)) : L) = ((u : ℤ) : L) := by simp
      rw [e, NumberField.house_intCast]
      simpa using log_product_decay_bounds.log_one_plus_u_bound h_hundred_le h_indep_family_2 one_le_exp_beta log_beta_bound hP1 wronskian_vanishing_membership (Nat.cast_nonneg u) hu
    have hpr : probability_x (fun o => w.twisted_module_map 1 (sh u) o ≠ signed_divisors.V none o + ((u : ℤ) : 𝓞 L) * signed_divisors.V (some (.inr signed_divisors.j)) o) ≤
        sc.τ / 4 := by
      have e : (fun o => w.twisted_module_map 1 (sh u) o ≠ signed_divisors.V none o + ((u : ℤ) : 𝓞 L) * signed_divisors.V (some (.inr signed_divisors.j)) o) =
          (fun o => w.twisted_module_map 1 (sh u) o ≠ w.twisted_module_map 1 (X x) o + ((u : ℤ) : 𝓞 L) * w.twisted_module_map 1 (X y) o) := by
        have theta_automorphic_eq : signed_divisors.V none = w.twisted_module_map 1 (X x) := by rw [← h_dvd_div]; rfl
        have ideal_coeff_eq : signed_divisors.V (some (.inr signed_divisors.j)) = w.twisted_module_map 1 (X y) := by rw [← hSU]; rfl
        rw [theta_automorphic_eq, ideal_coeff_eq]
      rw [e]
      refine (gluon_element_construction.off_diagonal_bound w hXY (u : ℤ)).trans ?_
      have := (log_product_decay_bounds.scaled_product_decay_bound h_hundred_le h_indep_family_2 h_c_ge_1000 h_bound_114 h_tau_fixed_2 (by positivity) h_moller_2 hP1 wronskian_vanishing_membership (Nat.cast_nonneg u) hu h_congruence_subgroup
        (Nat.cast_nonneg _) hQ).1
      simpa using this
    have h := linear_recurrence_and_polynomial_bounds.h_house_bound_9 ((u : ℤ) : 𝓞 L) hoff hh (w.twisted_module_map 1 (sh u)) ((hunif u).1.comp (inv_apply_2 (w.ext_galois_basis 1))) hpr (xs u)
      (swap_decomposition_construction.swap_update_preserves_property K hK hX h_weighted_bound_5 Λ (sh u) (hunif u))
    have e2 : (((signed_divisors.τ • ((u : ℤ) : 𝓞 L) : 𝓞 L)) : L) = ((u : 𝓞 L) : L) := by rw [h_bool_weight]; simp
    rw [e2] at h
    exact h
  have hN1 : 1 ≤ prime_ideal_degree p ^ Fintype.card w.D := Nat.one_le_pow _ _ (by omega)
  have hrange : ∀ f : saturation_set → algebraic_closure_zmod p.1.P, (∀ o, f o ∈ Set.range p.1.ι) →
      (Set.range f).ncard ≤ prime_ideal_degree p ^ Fintype.card w.D := gluon_element_construction.range_ncard_bound w p
  have log_bound_8 : Real.log ((prime_ideal_degree p ^ Fintype.card w.D : ℕ) : ℝ) ≤ r_val := by
    have h1 : Real.log ((prime_ideal_degree p ^ Fintype.card w.D : ℕ) : ℝ) ≤ Real.log r_val :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < prime_ideal_degree p ^ Fintype.card w.D)) (by push_cast; exact h_divides_2)
    have h2 := Real.log_le_sub_one_of_pos (show 0 < r_val by linarith)
    linarith
  set z := convex_combination_probabilistic_independence_bounds_3 w.W (fun α => compose_projection_inclusion p (X (pos α))) s with z_def_2
  have element_in_b : field_surj_onto w.tomasking_structure z := linear_bound_transfer.weighted_sum_over_injective_image_bound w p X hX pos hpos s
  have h_z_eq_neg_sum : p_adic_norm_formula z ≤ g.β * r_val ^ 3 := by
    have h := product_metric_entropy_bounds.product_entropy_diameter_bound (h := w.tomasking_structure) (fun α => compose_projection_inclusion p (X (pos α)))
      (fun α => (h_det_unit _).1.comp (fun v => p.1.ι (inv_apply_2 (w.ext_galois_basis 1) v))) hN1 (fun α => hrange _ fun o => ⟨_, rfl⟩) s
    have hsq : Real.sqrt (Real.log ((prime_ideal_degree p ^ Fintype.card w.D : ℕ) : ℝ)) ≤ r_val := by
      have h1 : Real.log ((prime_ideal_degree p ^ Fintype.card w.D : ℕ) : ℝ) ≤ r_val ^ 2 := log_bound_8.trans (by nlinarith)
      calc Real.sqrt _ ≤ Real.sqrt (r_val ^ 2) := Real.sqrt_le_sqrt h1
        _ = r_val := Real.sqrt_sq (by linarith)
    have hsum : ∑ α, (s α : ℝ) * Real.sqrt (Real.log ((prime_ideal_degree p ^ Fintype.card w.D : ℕ) : ℝ)) ≤
        ∑ _α : κ, g.β * r_val * r_val :=
      Finset.sum_le_sum fun α _ => mul_le_mul (hs α) hsq (Real.sqrt_nonneg _) (by positivity)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    have hκ : (Fintype.card κ : ℝ) ≤ r_val := K.card
    calc p_adic_norm_formula z ≤ _ := h
      _ ≤ _ := hsum
      _ ≤ r_val * (g.β * r_val * r_val) := mul_le_mul_of_nonneg_right hκ (by positivity)
      _ = g.β * r_val ^ 3 := by ring
  obtain ⟨u₀, u₁, h_witness_51, h_u, h_u0_le_u, hu₁, h_bundle_exists⟩ :=
    field_dyadic_ratio_existence.existence_of_good_indices_in_diophantine_approximation signed_divisors linear_recurrence_and_polynomial_bounds jacobian_u_bound_exp h_c_ge_1000 r_val h_indep_family_2 h_hundred_le hβ log_beta_bound p wronskian_vanishing_membership h_witness_46 z element_in_b h_z_eq_neg_sum xs last_component_5 hxn
  have h_equiv_relabeling : ∀ (γ : equiv_relabeling_as_monodromy_matrix) (u t : w.W.M.F),
      (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).b (γ • u) ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (γ • t)) = (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).b u ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one t) := fun γ u t => by
    rw [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, w.tomasking_structure.equivariant_linear_map p γ t, w.tomasking_structure.field_ext_b_invariant p γ u]
  have hvol : ∀ t : w.W.M.F, (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).atom_2 ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one t) = 0 := fun t => lattice_point_approximation.projection_kills_element _ t
  have h_norm_bound_36 : ∀ (u t t' : w.W.M.F), p_adic_norm_formula u ≤ r_val ^ 3 →
      (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).b u ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one t) ≤ (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).b u ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one t') + 2 * r_val ^ 3 * dist t t' := by
    intro u t t' hu
    have h1 := (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).b_lipschitz_in_n_continuous_lub_embedding_3 u (hvol t) (hvol t')
    have h2 := lattice_point_approximation.is_lipschitz_continuous_lub_embedding (w.valuation_subring_from_prime_ideal_valuation_galois_descent p) t t'
    have h3 : 0 ≤ dist ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one t) ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one t') := dist_nonneg
    have h5 : p_adic_norm_formula u * dist ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one t) ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one t') ≤ r_val ^ 3 * dist t t' :=
      mul_le_mul hu h2 h3 (by positivity)
    have reduction_coordinate_height_dichotomy := (abs_le.1 h1).2
    linarith
  let z₀ := convex_combination_probabilistic_independence_bounds_3 w.W (fun α => compose_projection_inclusion p (loc_action (G u₀) (X (pos α)))) s
  let z₁ := convex_combination_probabilistic_independence_bounds_3 w.W (fun α => compose_projection_inclusion p (loc_action (G u₁)⁻¹ (X (pos α)))) s
  let z₂ := convex_combination_probabilistic_independence_bounds_3 w.W (Function.update (fun α => compose_projection_inclusion p (X (pos α))) α₀
    (fun o => compose_projection_inclusion p (X x) o - compose_projection_inclusion p (X y) o)) s
  have hz₀ : G u₀ • z = z₀ := gluon_element_construction.g_smul_eq w p (fun α => X (pos α)) (fun α => h_det_unit _) s (G u₀)
  have hz₁ : G u₁ • z₁ = z := by
    rw [gluon_element_construction.g_smul_eq w p _ (fun α => (h_det_unit _).loc_action _) s (G u₁)]
    simp only [independent_family_measure.rename_involutive, z]
  set τ' : ℝ := (r_val ^ 1000)⁻¹ with hτ'
  set intertwining_data_cone_pullback_descent : ℝ := ∑ α, (s α : ℝ) * (2 * sqrt_three_tau_power_plus_tau_h τ' (Real.log ((prime_ideal_degree p ^ Fintype.card w.D : ℕ) : ℝ))) with intertwining_cone_pullback
  have tau_nonneg_3 : 0 ≤ τ' := by positivity
  have tau_inr_one : τ' ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ h_one_le_9)
  have h_discrepancy_bound : ∀ u : ℤ, (u.natAbs : ℝ) ≤ 8 * prime_ideal_degree p * g.β * sc.T ^ 2 →
      probability_x (fun o => w.twisted_module_map 1 (w.elementary_row_map 1 (X x) (fun o => (u : 𝓞 L) * w.twisted_module_map 1 (X y) o)) o ≠
        w.twisted_module_map 1 (X x) o + (u : 𝓞 L) * w.twisted_module_map 1 (X y) o) ≤ τ' := fun u hu =>
    (gluon_element_construction.off_diagonal_bound w hXY u).trans (log_product_decay_bounds.scaled_product_decay_bound h_hundred_le h_indep_family_2 h_c_ge_1000 h_bound_114 h_tau_fixed_2 (by positivity) h_moller_2 hP1 wronskian_vanishing_membership
      (Nat.cast_nonneg _) hu h_congruence_subgroup (Nat.cast_nonneg _) hQ).2
  have kernel_nonzero : ∀ α, α ≠ α₀ → pos α ≠ x := fun α hα h => hα (hpos (h.trans hα₀.symm))
  have scalar_matrix_zero : ((u₀ : ℤ) : algebraic_closure_zmod p.1.P) = 0 := by
    rw [Int.cast_natCast]; exact (CharP.cast_eq_zero_iff (algebraic_closure_zmod p.1.P) (prime_ideal_degree p) u₀).2 (Nat.dvd_of_mod_eq_zero h_witness_51)
  have card_cast_mul : ((u₁ : ℤ) : algebraic_closure_zmod p.1.P) = 1 := by
    rw [Int.cast_natCast, CharP.cast_eq_mod (algebraic_closure_zmod p.1.P) (prime_ideal_degree p) u₁, h_u, Nat.cast_one]
  have hd₀ : dist z₀ z ≤ intertwining_data_cone_pullback_descent := by
    refine product_metric_entropy_bounds.dist_weighted_sum_bound (h := w.tomasking_structure) _ _ (fun α => ((h_det_unit _).loc_action _).1.comp (fun v => p.1.ι (inv_apply_2 (w.ext_galois_basis 1) v)))
      (fun α => (h_det_unit _).1.comp (fun v => p.1.ι (inv_apply_2 (w.ext_galois_basis 1) v))) (fun α => hrange _ fun o => ⟨_, rfl⟩)
      (fun α => hrange _ fun o => ⟨_, rfl⟩) tau_nonneg_3 tau_inr_one (fun α => ?_) s
    by_cases hα : α = α₀
    · subst hα
      rw [hα₀, wronskian_valuation_bounds]
      refine (entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability.density_monotone_equidistribution_zeta_properties_3 fun o ho heq => ho ?_).trans (h_discrepancy_bound u₀ (by simpa using h_u0_le_u))
      show p.1.ι (w.twisted_module_map 1 _ o) = p.1.ι (w.twisted_module_map 1 (X x) o)
      rw [heq, map_add, map_mul, map_intCast, scalar_matrix_zero, zero_mul, add_zero]
    · rw [(field_descent_to_valuation _ _ (kernel_nonzero α hα)).1, entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability.prob_of_false (fun o h => h rfl)]; exact tau_nonneg_3
  have h_loc_diff : Loc (fun o => compose_projection_inclusion p (X x) o - compose_projection_inclusion p (X y) o) :=
    hXY.1.comp (fun v => p.1.ι (inv_apply_2 (w.ext_galois_basis 1) v.1) - p.1.ι (inv_apply_2 (w.ext_galois_basis 1) v.2))
  have h_nm : ∀ o, compose_projection_inclusion p (X x) o - compose_projection_inclusion p (X y) o ∈ Set.range p.1.ι := fun o => ⟨_, map_sub p.1.ι _ _⟩
  have hZ' : ∀ α, Function.update (fun α => compose_projection_inclusion p (X (pos α))) α₀ (fun o => compose_projection_inclusion p (X x) o - compose_projection_inclusion p (X y) o) α =
      if α = α₀ then (fun o => compose_projection_inclusion p (X x) o - compose_projection_inclusion p (X y) o) else compose_projection_inclusion p (X (pos α)) := fun α => by
    by_cases h : α = α₀
    · subst h; simp
    · simp [Function.update_of_ne h, h]
  have hd₁ : dist z₁ z₂ ≤ intertwining_data_cone_pullback_descent := by
    refine product_metric_entropy_bounds.dist_weighted_sum_bound (h := w.tomasking_structure) _ _ (fun α => ((h_det_unit _).loc_action _).1.comp (fun v => p.1.ι (inv_apply_2 (w.ext_galois_basis 1) v)))
      (fun α => ?_) (fun α => hrange _ fun o => ⟨_, rfl⟩) (fun α => hrange _ fun o => ?_) tau_nonneg_3 tau_inr_one (fun α => ?_) s
    · rw [hZ']; split_ifs
      · exact h_loc_diff
      · exact (h_det_unit _).1.comp (fun v => p.1.ι (inv_apply_2 (w.ext_galois_basis 1) v))
    · rw [hZ']; split_ifs
      · exact h_nm o
      · exact ⟨_, rfl⟩
    · by_cases hα : α = α₀
      · subst hα
        rw [hZ', if_pos rfl, hα₀, term_vzvylp, ← Int.cast_neg]
        have hw := h_discrepancy_bound (-(u₁ : ℤ)) (by simpa using hu₁)
        refine le_trans (entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability.density_monotone_equidistribution_zeta_properties_3 ?_) hw
        intro o ho heq
        apply ho
        show p.1.ι (w.twisted_module_map 1 _ o) = p.1.ι (w.twisted_module_map 1 (X x) o) - p.1.ι (w.twisted_module_map 1 (X y) o)
        rw [heq, map_add, map_mul, map_intCast, Int.cast_neg, card_cast_mul]
        ring
      · rw [hZ', if_neg hα, (field_descent_to_valuation _ _ (kernel_nonzero α hα)).2, entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability.prob_of_false (fun o h => h rfl)]; exact tau_nonneg_3
  have multi_index_state_construction : (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).b (Λ.scaled_y0 X) ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one z₂) ≤
      (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).b (Λ.scaled_y0 X) (eval_composed_map w p X (Function.update pos α₀ y) s) :=
    locality_bilinear_evaluation.bilinear_form_inequality_with_update w p Λ X hX hxy h_deriv_approx pos hpos α₀ hα₀ hy s
  have le_one_of_le_enum : (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).b (Λ.scaled_y0 X) (eval_composed_map w p X pos s) ≤
      (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).b (xs u₀) ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one z) + 2 * r_val ^ 3 * dist z₀ z := by
    have e : (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).b (Λ.scaled_y0 X) (eval_composed_map w p X pos s) = (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).b (xs u₀) ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one z₀) := by
      rw [← hz₀, show xs u₀ = G u₀ • Λ.scaled_y0 X from (hxs u₀).symm, h_equiv_relabeling]; rfl
    rw [e]; exact h_norm_bound_36 _ _ _ (hxn _)
  have mixed_sub : (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).b (xs u₁) ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one z) ≤
      (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).b (Λ.scaled_y0 X) ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one z₂) + 2 * r_val ^ 3 * dist z₁ z₂ := by
    have e : (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).b (xs u₁) ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one z) = (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).b (Λ.scaled_y0 X) ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one z₁) := by
      rw [← hz₁, show xs u₁ = G u₁ • Λ.scaled_y0 X from (hxs u₁).symm, h_equiv_relabeling]
    rw [e]; exact h_norm_bound_36 _ _ _ h_phi_in_subalg
  have beta_ne_zero : 0 ≤ g.β := by linarith
  have valuation_subring_integral : 0 < r_val := by linarith
  have obtain_extra_2 : max signed_divisors.D₁ 0 / g.β ≤ lam := by
    have h_upper_bound_13 := monotone_norm_bounds.bound_monotone_upper_monotone_norm_bounds h_shift_result_2 (le_max_left hi 0)
    have h := swap_decomposition_construction.d1_upper_bound_by_hi h_weighted_bound_5 h_upper_bound_13 ⟨by linarith, le_max_right _ _⟩
    rw [h_witness_46] at h
    have hm : max signed_divisors.D₁ 0 ≤ g.β * max hi 0 := max_le h (mul_nonneg beta_ne_zero (le_max_right _ _))
    have hmax : max hi 0 ≤ lam := max_le hhi is_homogeneous_2
    rw [div_le_iff₀ (by linarith)]
    calc max signed_divisors.D₁ 0 ≤ g.β * max hi 0 := hm
      _ ≤ g.β * lam := mul_le_mul_of_nonneg_left hmax beta_ne_zero
      _ = lam * g.β := mul_comm _ _
  have h_log_cubed_nonneg : 0 ≤ sqrt_three_tau_power_plus_tau_h τ' (Real.log ((prime_ideal_degree p ^ Fintype.card w.D : ℕ) : ℝ)) := Real.sqrt_nonneg _
  have hk := log_product_decay_bounds.sqrt_three_tau_power_bound h_hundred_le (Real.log_nonneg (by exact_mod_cast hN1)) log_bound_8 tau_nonneg_3 le_rfl
  have he_exists : 4 * r_val ^ 3 * intertwining_data_cone_pullback_descent ≤ g.β * r_val ^ (-50 : ℤ) / 2 := by
    have h_product_pos : 0 ≤ g.β * r_val := mul_nonneg beta_ne_zero valuation_subring_integral.le
    have hsum : intertwining_data_cone_pullback_descent ≤ ∑ _α : κ, g.β * r_val * (2 * (2 * (r_val ^ 375)⁻¹)) :=
      Finset.sum_le_sum fun α _ => mul_le_mul (hs α) (by linarith) (by linarith) h_product_pos
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    have hκ : (Fintype.card κ : ℝ) ≤ r_val := K.card
    have hpos : 0 ≤ g.β * r_val * (2 * (2 * (r_val ^ 375)⁻¹)) := mul_nonneg h_product_pos (by positivity)
    have h1 : intertwining_data_cone_pullback_descent ≤ r_val * (g.β * r_val * (2 * (2 * (r_val ^ 375)⁻¹))) :=
      hsum.trans (mul_le_mul_of_nonneg_right hκ hpos)
    have key : 32 * r_val ^ 55 ≤ r_val ^ 375 := by
      have h32 : (32 : ℝ) ≤ r_val ^ 320 := le_trans (by norm_num : (32 : ℝ) ≤ 100)
        ((le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 100) (by norm_num : 320 ≠ 0)).trans (pow_le_pow_left₀ (by norm_num) h_hundred_le 320))
      calc 32 * r_val ^ 55 ≤ r_val ^ 320 * r_val ^ 55 := mul_le_mul_of_nonneg_right h32 (by positivity)
        _ = r_val ^ 375 := by ring
    have e1 : 4 * r_val ^ 3 * (r_val * (g.β * r_val * (2 * (2 * (r_val ^ 375)⁻¹)))) =
        16 * g.β * r_val ^ 5 / r_val ^ 375 := by field_simp; ring
    have e2 : g.β * r_val ^ (-50 : ℤ) / 2 = g.β / (2 * r_val ^ 50) := by
      rw [zpow_neg]; norm_cast; field_simp
    have h2 : 16 * g.β * r_val ^ 5 / r_val ^ 375 ≤ g.β / (2 * r_val ^ 50) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_left key beta_ne_zero
      calc 16 * g.β * r_val ^ 5 * (2 * r_val ^ 50) = g.β * (32 * r_val ^ 55) := by ring
        _ ≤ g.β * r_val ^ 375 := this
    calc 4 * r_val ^ 3 * intertwining_data_cone_pullback_descent ≤ 4 * r_val ^ 3 * (r_val * (g.β * r_val * (2 * (2 * (r_val ^ 375)⁻¹)))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := e1
      _ ≤ _ := h2
      _ = _ := e2.symm
  have hL := log_product_decay_bounds.log_product_bounds h_hundred_le h_indep_family_2 one_le_exp_beta
  have hfin : 6 * Real.log (8 * g.β * sc.T ^ 2) * max signed_divisors.D₁ 0 / g.β ≤ 16 * Real.log (g.β * r_val ^ 61) * lam := by
    rw [mul_div_assoc]
    calc 6 * Real.log (8 * g.β * sc.T ^ 2) * (max signed_divisors.D₁ 0 / g.β) ≤ 6 * Real.log (8 * g.β * sc.T ^ 2) * lam :=
          mul_le_mul_of_nonneg_left obtain_extra_2 (mul_nonneg (by norm_num) hL.1)
      _ ≤ 16 * Real.log (g.β * r_val ^ 61) * lam := mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) hL.2 hL.1 (by norm_num)) is_homogeneous_2
  have h_d0_nonneg : 2 * r_val ^ 3 * dist z₀ z ≤ 2 * r_val ^ 3 * intertwining_data_cone_pullback_descent := mul_le_mul_of_nonneg_left hd₀ (by positivity)
  have h_respects_complexes_2 : 2 * r_val ^ 3 * dist z₁ z₂ ≤ 2 * r_val ^ 3 * intertwining_data_cone_pullback_descent := mul_le_mul_of_nonneg_left hd₁ (by positivity)
  linarith only [le_one_of_le_enum, h_bundle_exists, mixed_sub, multi_index_state_construction, hfin, he_exists, h_d0_nonneg, h_respects_complexes_2]

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
