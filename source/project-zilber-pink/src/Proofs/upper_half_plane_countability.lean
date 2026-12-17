import Mathlib
import Proofs.germ_transcendence_foundation
import Proofs.theta_vanishing_modular_invariance
import Proofs.place_weight_vanishing
import Proofs.sl2_matrix_divisibility
import Proofs.resultant_growth_hypothesis
import Proofs.discriminant_cusp_form
import Proofs.weierstrass_j_invariant_lattice
import Proofs.hecke_finiteness_tangent
import Proofs.hecke_algebraicity_countable
import Proofs.sl2_mobius_differentiability
import Proofs.prime_ideal_transcendence
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ideal_geometry_conjectures.Z.mobius_transfer

open MvPolynomial

noncomputable section

theorem j_function_agreement {z : ℂ} (h : 0 < z.im) : ideal_geometry_conjectures.upper_half_part z = abc_analytic_foundation.upper_half_part z := by
  rw [ideal_geometry_conjectures.upper_half_part, dif_pos h, abc_analytic_foundation.J.sl2z_matrix_mobius_j_invariant.j_invariant_eq_on_subtype (show z ∈ abc_analytic_foundation.bounded_coefficient_condition_bounded_growth_radical from h)]

theorem preimage_countable_under_injective_map (b_norm_bound : ideal_geometry_conjectures.Z.zero_sets_countable) {z : ideal_geometry_conjectures.Z.unit_interval → ℂ} (h_z_in_analytic : z ∈ ideal_geometry_conjectures.Z.matrix_entrywise_analytic_complex_structure_analytic_matrices)
    (hnc : ∃ s s' : ideal_geometry_conjectures.Z.unit_interval, z s ≠ z s') {C : Set ℂ} (hC : C.Countable) :
    {s : ideal_geometry_conjectures.Z.unit_interval | z s ∈ C}.Countable := by
  have e : {s : ideal_geometry_conjectures.Z.unit_interval | z s ∈ C} =
      ⋃ c ∈ C, {s : ideal_geometry_conjectures.Z.unit_interval | (z - algebraMap ℂ (ideal_geometry_conjectures.Z.unit_interval → ℂ) c) s = 0} := by
    ext s; simp [sub_eq_zero]
  rw [e]
  refine hC.biUnion fun c _ => b_norm_bound _ ?_ ?_
  · exact ideal_geometry_conjectures.Z.matrix_entrywise_analytic_complex_structure_analytic_matrices.sub_mem h_z_in_analytic (ideal_geometry_conjectures.Z.matrix_entrywise_analytic_complex_structure_analytic_matrices.algebraMap_mem c)
  · intro h0
    obtain ⟨s, s', hss⟩ := hnc
    apply hss
    have h1 := congrFun h0 s
    have h2 := congrFun h0 s'
    simp [sub_eq_zero] at h1 h2
    rw [h1, h2]

theorem fiber_countable_mobius_transfer (a : ℂ) : {u : ℂ | u ∈ abc_analytic_foundation.bounded_coefficient_condition_bounded_growth_radical ∧ abc_analytic_foundation.upper_half_part u = a}.Countable := by
  have := abc_analytic_foundation.C.adic_approximation_ratios.special_linear_group_2Z_countable
  rcases Set.eq_empty_or_nonempty {u : ℂ | u ∈ abc_analytic_foundation.bounded_coefficient_condition_bounded_growth_radical ∧ abc_analytic_foundation.upper_half_part u = a} with h | ⟨u0, hu0, h_val_lt_one_2⟩
  · rw [h]; exact Set.countable_empty
  · refine (Set.countable_range (fun γ : Matrix.SpecialLinearGroup (Fin 2) ℤ =>
      ((γ • (⟨u0, hu0⟩ : UpperHalfPlane) : UpperHalfPlane) : ℂ))).mono ?_
    rintro u ⟨hu, h_j_comp_u⟩
    obtain ⟨γ, hγ⟩ := abc_analytic_foundation.J.j_invariant_fundamental_domain_alt ⟨u0, hu0⟩ ⟨u, hu⟩
      (by rw [← abc_analytic_foundation.J.sl2z_matrix_mobius_j_invariant.j_invariant_eq_on_subtype hu0, ← abc_analytic_foundation.J.sl2z_matrix_mobius_j_invariant.j_invariant_eq_on_subtype hu, h_val_lt_one_2, h_j_comp_u])
    exact ⟨γ, (congrArg (fun τ : UpperHalfPlane => (τ : ℂ)) hγ).symm⟩

theorem preimage_countable_upper_half_plane (b_norm_bound : ideal_geometry_conjectures.Z.zero_sets_countable) {z : ideal_geometry_conjectures.Z.unit_interval → ℂ} (h_z_in_analytic : z ∈ ideal_geometry_conjectures.Z.matrix_entrywise_analytic_complex_structure_analytic_matrices)
    (hz : ∀ s, 0 < (z s).im) (hnc : ∃ s s' : ideal_geometry_conjectures.Z.unit_interval, z s ≠ z s') {B : Set ℂ}
    (hB : B.Countable) : {s : ideal_geometry_conjectures.Z.unit_interval | abc_analytic_foundation.upper_half_part (z s) ∈ B}.Countable := by
  refine (preimage_countable_under_injective_map b_norm_bound h_z_in_analytic hnc (hB.biUnion fun a _ => fiber_countable_mobius_transfer a)).mono ?_
  intro s hs
  simp only [Set.mem_setOf_eq, Set.mem_iUnion]
  exact ⟨_, hs, hz s, rfl⟩

theorem index_type_uncountable_mobius_transfer : ¬ (Set.univ : Set ideal_geometry_conjectures.Z.unit_interval).Countable := by
  intro h
  have h1 : Countable ideal_geometry_conjectures.Z.unit_interval := Set.countable_univ_iff.mp h
  have h2 := Cardinal.mk_Ioo_real (show (0 : ℝ) < 1 by norm_num)
  have h3 : Cardinal.mk ideal_geometry_conjectures.Z.unit_interval ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
  rw [h2] at h3
  exact absurd h3 (not_le.mpr Cardinal.aleph0_lt_continuum)

theorem integer_weight_existence {α ι : Type} {A : Set α} (hA : ¬ A.Countable) {I : Set ι} (hI : I.Countable)
    (B : ι → Set α) (hsub : A ⊆ ⋃ i ∈ I, B i) : ∃ i ∈ I, ¬ (B i).Countable := by
  by_contra h
  push Not at h
  exact hA ((hI.biUnion h).mono hsub)

theorem mv_poly_eval_differentiable_mobius_transfer {n : ℕ} (P : MvPolynomial (Fin n) ℂ) {f : ℂ → Fin n → ℂ} {u : ℂ}
    (hf : ∀ k, DifferentiableAt ℂ (fun v => f v k) u) :
    DifferentiableAt ℂ (fun v => MvPolynomial.eval (f v) P) u := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p k hp => simp only [map_mul, MvPolynomial.eval_X]; exact hp.mul (hf k)

theorem upper_half_plane_is_infinite : abc_analytic_foundation.bounded_coefficient_condition_bounded_growth_radical.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ((n : ℂ) + 1) * Complex.I) ?_ ?_
  · intro a b h
    have h' := congrArg Complex.im h
    simp at h'
    exact_mod_cast h'
  · intro n
    show 0 < (((n : ℂ) + 1) * Complex.I).im
    simp
    positivity

end

end ideal_geometry_conjectures.Z.mobius_transfer

namespace ideal_geometry_conjectures.Z.mobius_transfer

open MvPolynomial

noncomputable section

theorem aeval_eq_eval_mv_polynomial {n : ℕ} (x : Fin n → ℂ) (F : MvPolynomial (Fin n) ℂ) :
    MvPolynomial.aeval x F = MvPolynomial.eval x F := by
  rw [MvPolynomial.aeval_def, Algebra.algebraMap_self]
  rfl

theorem hypersurface_krull_dim_le_one (f : MvPolynomial (Fin 2) ℂ) (hf : f ≠ 0) :
    ringKrullDim (MvPolynomial (Fin 2) ℂ ⧸ Ideal.span {f}) ≤ 1 := by
  have h1 := ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero hf)
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field] at h1
  simp only [Nat.card_eq_fintype_card, ENat.card_eq_coe_fintype_card, Fintype.card_fin, Nat.cast_ofNat,
    zero_add] at h1
  generalize ringKrullDim (MvPolynomial (Fin 2) ℂ ⧸ Ideal.span {f}) = d at h1 ⊢
  induction d using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe e =>
    induction e using ENat.recTopCoe with
    | top =>
      exfalso
      have h5 : (((⊤ : ℕ∞) + 1 : ℕ∞) : WithBot ℕ∞) ≤ ((2 : ℕ∞) : WithBot ℕ∞) := h1
      have reduction_coordinate_height_dichotomy := WithBot.coe_le_coe.mp h5
      simp at reduction_coordinate_height_dichotomy
    | coe n =>
      have h5 : (((n : ℕ∞) + 1 : ℕ∞) : WithBot ℕ∞) ≤ ((2 : ℕ∞) : WithBot ℕ∞) := h1
      have reduction_coordinate_height_dichotomy := WithBot.coe_le_coe.mp h5
      have h3 : n + 1 ≤ 2 := by exact_mod_cast reduction_coordinate_height_dichotomy
      have h4 : n ≤ 1 := by omega
      show (((n : ℕ∞)) : WithBot ℕ∞) ≤ ((1 : ℕ∞) : WithBot ℕ∞)
      exact WithBot.coe_le_coe.mpr (by exact_mod_cast h4)

theorem prime_poly_curve_characterization (f : MvPolynomial (Fin 2) ℂ) (hf : Prime f) :
    ∃ C : abc_analytic_foundation.step_function_structure_matrix_step_filtration_foundations 2, (∀ x, x ∈ C.V ↔ MvPolynomial.eval x f = 0) ∧
      ∀ k : Fin 2, k ∈ C.S ↔ ∀ a : ℂ, MvPolynomial.X k - MvPolynomial.C a ∉ Ideal.span {f} := by
  have hp : (Ideal.span {f}).IsPrime := (Ideal.span_singleton_prime hf.ne_zero).mpr hf
  obtain ⟨C, hV, hS, -⟩ := abc_analytic_foundation.E.substitution_degree_bounds_public ℂ 2 (Ideal.span {f}) hp (hypersurface_krull_dim_le_one f hf.ne_zero)
  refine ⟨C, fun x => ?_, hS⟩
  rw [abc_analytic_foundation.step_function_structure_matrix_step_filtration_foundations.V] at *
  rw [hV]
  constructor
  · intro hx
    have := hx f (Ideal.subset_span rfl)
    rwa [aeval_eq_eval_mv_polynomial] at this
  · intro hx F hF
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.mp hF
    rw [aeval_eq_eval_mv_polynomial, map_mul, hx, mul_zero]

theorem sl2_evaluation_decomposition (G : MvPolynomial (Fin 2) ℂ) (hG : G ≠ 0) (v : ideal_geometry_conjectures.Z.unit_interval → Fin 2 → ℂ)
    (h_last_component_5 : ∀ s, MvPolynomial.eval (v s) G = 0) :
    ∃ f : MvPolynomial (Fin 2) ℂ, Prime f ∧ ¬ {s | MvPolynomial.eval (v s) f = 0}.Countable := by
  classical
  obtain ⟨fs, bilinear_form_sub_left, u, hu⟩ := UniqueFactorizationMonoid.exists_prime_factors G hG
  have hsub : (Set.univ : Set ideal_geometry_conjectures.Z.unit_interval) ⊆ ⋃ f ∈ (fs.toFinset :
      Set (MvPolynomial (Fin 2) ℂ)), {s | MvPolynomial.eval (v s) f = 0} := by
    intro s _
    have h0 : MvPolynomial.eval (v s) (fs.prod * ↑u) = 0 := by
      rw [hu]; exact h_last_component_5 s
    rw [map_mul, map_multiset_prod] at h0
    have hu0 : MvPolynomial.eval (v s) (↑u : MvPolynomial (Fin 2) ℂ) ≠ 0 :=
      (u.isUnit.map (MvPolynomial.eval (v s))).ne_zero
    have h1 := (mul_eq_zero.mp h0).resolve_right hu0
    obtain ⟨a, ha, ha0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h1)
    simp only [Set.mem_iUnion]
    exact ⟨a, by simpa using ha, ha0⟩
  obtain ⟨f, hf, hfc⟩ := integer_weight_existence index_type_uncountable_mobius_transfer (Finset.countable_toSet _) _ hsub
  exact ⟨f, bilinear_form_sub_left f (by simpa using hf), hfc⟩

def linear_form_row0 (γ : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ) (k : Fin 2) : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.C ((γ k 0 0 : ℤ) : ℂ) * MvPolynomial.X k + MvPolynomial.C ((γ k 0 1 : ℤ) : ℂ)

def linear_form_row1 (γ : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ) (k : Fin 2) : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.C ((γ k 1 0 : ℤ) : ℂ) * MvPolynomial.X k + MvPolynomial.C ((γ k 1 1 : ℤ) : ℂ)

def substitute_linear_forms (γ : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ) (H : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial (Fin 2) ℂ :=
  ∑ m ∈ H.support, MvPolynomial.C (H.coeff m) *
    ∏ k, (linear_form_row0 γ k ^ m k * linear_form_row1 γ k ^ (H.degreeOf k - m k))

theorem eval_substituted_polynomial (γ : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ) (H : MvPolynomial (Fin 2) ℂ)
    (v : Fin 2 → ℂ) (boolean_component_weight : ∀ k, v k ∈ abc_analytic_foundation.bounded_coefficient_condition_bounded_growth_radical) :
    MvPolynomial.eval v (substitute_linear_forms γ H) =
      (∏ k, (((γ k 1 0 : ℤ) : ℂ) * v k + ((γ k 1 1 : ℤ) : ℂ)) ^ H.degreeOf k) *
        MvPolynomial.eval (abc_analytic_foundation.multiplicative_action_instance γ v) H := by
  rw [MvPolynomial.eval_eq' (abc_analytic_foundation.multiplicative_action_instance γ v) H, Finset.mul_sum]
  simp only [substitute_linear_forms, linear_form_row0, linear_form_row1, map_sum, map_mul, map_prod, map_pow, map_add, MvPolynomial.eval_C,
    MvPolynomial.eval_X]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [mul_left_comm, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  have hle : m k ≤ H.degreeOf k := MvPolynomial.monomial_le_degreeOf k hm
  have hd := abc_analytic_foundation.I.sl2z_action_upper_half_plane_topology.positive_det_nonzero_entry (γ k) (boolean_component_weight k)
  have hd' : v k * ((γ k 1 0 : ℤ) : ℂ) + ((γ k 1 1 : ℤ) : ℂ) ≠ 0 := by rwa [mul_comm] at hd
  simp only [abc_analytic_foundation.multiplicative_action_instance, abc_analytic_foundation.gamma_order_equiv]
  rw [div_pow]
  conv_rhs => rw [← Nat.sub_add_cancel hle, pow_add]
  field_simp

theorem mobius_involutive (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) {t : ℂ} (ht : t ∈ abc_analytic_foundation.bounded_coefficient_condition_bounded_growth_radical) :
    abc_analytic_foundation.gamma_order_equiv γ (abc_analytic_foundation.gamma_order_equiv γ⁻¹ t) = t := by
  have h1 := abc_analytic_foundation.I.sl2z_action_compat_coe γ⁻¹ ⟨t, ht⟩
  have h2 := abc_analytic_foundation.I.sl2z_action_compat_coe γ (γ⁻¹ • (⟨t, ht⟩ : UpperHalfPlane))
  rw [h1, h2, smul_inv_smul]

theorem substituted_polynomial_nonzero (γ : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ) (H : MvPolynomial (Fin 2) ℂ)
    (hH : H ≠ 0) : substitute_linear_forms γ H ≠ 0 := by
  intro hQ
  apply hH
  refine MvPolynomial.funext_set (fun _ => abc_analytic_foundation.bounded_coefficient_condition_bounded_growth_radical) (fun _ => upper_half_plane_is_infinite) fun t ht => ?_
  have ht' : ∀ k, t k ∈ abc_analytic_foundation.bounded_coefficient_condition_bounded_growth_radical := fun k => ht k (Set.mem_univ k)
  let v : Fin 2 → ℂ := fun k => abc_analytic_foundation.gamma_order_equiv (γ k)⁻¹ (t k)
  have boolean_component_weight : ∀ k, v k ∈ abc_analytic_foundation.bounded_coefficient_condition_bounded_growth_radical := fun k => abc_analytic_foundation.I.sl2z_action_upper_half_plane_topology.sl2_action_preserves_upper_half_plane _ (ht' k)
  have hact : abc_analytic_foundation.multiplicative_action_instance γ v = t := funext fun k => mobius_involutive (γ k) (ht' k)
  have e := eval_substituted_polynomial γ H v boolean_component_weight
  rw [hQ, map_zero, hact] at e
  have H_product_rule : (∏ k, (((γ k 1 0 : ℤ) : ℂ) * v k + ((γ k 1 1 : ℤ) : ℂ)) ^ H.degreeOf k) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (abc_analytic_foundation.I.sl2z_action_upper_half_plane_topology.positive_det_nonzero_entry (γ k) (boolean_component_weight k))
  rw [map_zero]
  exact ((mul_eq_zero.mp e.symm).resolve_left H_product_rule)

end

end ideal_geometry_conjectures.Z.mobius_transfer

namespace ideal_geometry_conjectures.Z.mobius_transfer

open MvPolynomial

noncomputable section

abbrev int_2x2_matrix : Type := Matrix (Fin 2) (Fin 2) ℤ

theorem upper_half_plane_is_open_mobius_transfer : IsOpen abc_analytic_foundation.bounded_coefficient_condition_bounded_growth_radical := isOpen_lt continuous_const Complex.continuous_im

theorem same_j_invariant_implies_SL2Z_equivalence {a b : ℂ} (ha : a ∈ abc_analytic_foundation.bounded_coefficient_condition_bounded_growth_radical) (hb : b ∈ abc_analytic_foundation.bounded_coefficient_condition_bounded_growth_radical) (h : abc_analytic_foundation.upper_half_part a = abc_analytic_foundation.upper_half_part b) :
    ∃ g : Matrix.SpecialLinearGroup (Fin 2) ℤ, a = abc_analytic_foundation.gamma_order_equiv g b := by
  obtain ⟨γ, hγ⟩ := abc_analytic_foundation.J.j_invariant_fundamental_domain_alt ⟨b, hb⟩ ⟨a, ha⟩
    (by rw [← abc_analytic_foundation.J.sl2z_matrix_mobius_j_invariant.j_invariant_eq_on_subtype hb, ← abc_analytic_foundation.J.sl2z_matrix_mobius_j_invariant.j_invariant_eq_on_subtype ha, h])
  refine ⟨γ, ?_⟩
  rw [abc_analytic_foundation.I.sl2z_action_compat_coe γ ⟨b, hb⟩, ← hγ]

theorem mobius_preserves_relation (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) {a : ℂ} (ha : a ∈ abc_analytic_foundation.bounded_coefficient_condition_bounded_growth_radical) :
    abc_analytic_foundation.mobius_fixed_point (γ : int_2x2_matrix) a (abc_analytic_foundation.gamma_order_equiv γ a) := by
  have := abc_analytic_foundation.J.sl2z_matrix_mobius_j_invariant.sl2z_mobius_action γ ⟨a, ha⟩
  rwa [← abc_analytic_foundation.I.sl2z_action_compat_coe] at this

theorem linear_factor_not_in_ideal (b_norm_bound : ideal_geometry_conjectures.Z.zero_sets_countable) {z w : ideal_geometry_conjectures.Z.unit_interval → ℂ} (h_z_in_analytic : z ∈ ideal_geometry_conjectures.Z.matrix_entrywise_analytic_complex_structure_analytic_matrices)
    (h_w_ne_zero : w ∈ ideal_geometry_conjectures.Z.matrix_entrywise_analytic_complex_structure_analytic_matrices) (hz : ∀ s, 0 < (z s).im) (hw : ∀ s, 0 < (w s).im)
    (h_z_injective : ∃ s s' : ideal_geometry_conjectures.Z.unit_interval, z s ≠ z s') (h_w_injective : ∃ s s' : ideal_geometry_conjectures.Z.unit_interval, w s ≠ w s')
    (f : MvPolynomial (Fin 2) ℂ)
    (hA : ¬ {s | MvPolynomial.eval ![abc_analytic_foundation.upper_half_part (z s), abc_analytic_foundation.upper_half_part (w s)] f = 0}.Countable) (k : Fin 2)
    (a : ℂ) : MvPolynomial.X k - MvPolynomial.C a ∉ Ideal.span {f} := by
  intro hmem
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.mp hmem
  apply hA
  have key : ∀ s, MvPolynomial.eval ![abc_analytic_foundation.upper_half_part (z s), abc_analytic_foundation.upper_half_part (w s)] f = 0 →
      ![abc_analytic_foundation.upper_half_part (z s), abc_analytic_foundation.upper_half_part (w s)] k = a := by
    intro s hs
    have e : MvPolynomial.eval ![abc_analytic_foundation.upper_half_part (z s), abc_analytic_foundation.upper_half_part (w s)] (MvPolynomial.X k - MvPolynomial.C a) = 0 := by
      rw [← hg, map_mul, hs, mul_zero]
    simpa [sub_eq_zero] using e
  fin_cases k
  · refine (preimage_countable_upper_half_plane b_norm_bound h_z_in_analytic hz h_z_injective (Set.countable_singleton a)).mono ?_
    intro s hs
    simpa using key s hs
  · refine (preimage_countable_upper_half_plane b_norm_bound h_w_ne_zero hw h_w_injective (Set.countable_singleton a)).mono ?_
    intro s hs
    simpa using key s hs

theorem existence_of_dependent_basis (b_norm_bound : ideal_geometry_conjectures.Z.zero_sets_countable) {z w : ideal_geometry_conjectures.Z.unit_interval → ℂ} (h_z_in_analytic : z ∈ ideal_geometry_conjectures.Z.matrix_entrywise_analytic_complex_structure_analytic_matrices)
    (hz : ∀ s, 0 < (z s).im) (hw : ∀ s, 0 < (w s).im)
    (h_z_injective : ∃ s s' : ideal_geometry_conjectures.Z.unit_interval, z s ≠ z s') (f : MvPolynomial (Fin 2) ℂ) (C : abc_analytic_foundation.step_function_structure_matrix_step_filtration_foundations 2)
    (hS : C.S.Nonempty) (hV : ∀ x, x ∈ C.V ↔ MvPolynomial.eval x f = 0)
    (hA : ¬ {s | MvPolynomial.eval ![abc_analytic_foundation.upper_half_part (z s), abc_analytic_foundation.upper_half_part (w s)] f = 0}.Countable) :
    ∃ β : abc_analytic_foundation.analytic_data_structure 2, abc_analytic_foundation.Over β C ∧ ∃ γ : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ,
      ¬ {s | ∃ u ∈ abc_analytic_foundation.R, ![z s, w s] = abc_analytic_foundation.multiplicative_action_instance γ (β.β u)}.Countable := by
  obtain ⟨𝓑, h_cover_9, h_distinct_emb, kernel_vanishes_on_range_complement, hV0, hcov⟩ := abc_analytic_foundation.P.distinct_embeddings_close_at_prime_holds 2 C hS
  have := abc_analytic_foundation.C.adic_approximation_ratios.special_linear_group_2Z_countable
  set A := {s | MvPolynomial.eval ![abc_analytic_foundation.upper_half_part (z s), abc_analytic_foundation.upper_half_part (w s)] f = 0} with ha_def_2
  set diophantine_triple_conditions := {s : ideal_geometry_conjectures.Z.unit_interval | abc_analytic_foundation.upper_half_part (z s) ∈ (fun p : Fin 2 → ℂ => p 0) '' kernel_vanishes_on_range_complement} with witness_def
  have volume_zero : diophantine_triple_conditions.Countable := preimage_countable_upper_half_plane b_norm_bound h_z_in_analytic hz h_z_injective ((hV0.image _).countable)
  have hA' : ¬ (A \ diophantine_triple_conditions).Countable := by
    intro h
    refine hA ((h.union volume_zero).mono fun s hs => ?_)
    by_cases hb : s ∈ diophantine_triple_conditions
    · exact Or.inr hb
    · exact Or.inl ⟨hs, hb⟩
  have hI : (𝓑 ×ˢ (Set.univ : Set (Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ))).Countable :=
    h_cover_9.countable.prod Set.countable_univ
  have hsub : A \ diophantine_triple_conditions ⊆ ⋃ p ∈ 𝓑 ×ˢ (Set.univ : Set (Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ)),
      {s | ∃ u ∈ abc_analytic_foundation.R, ![z s, w s] = abc_analytic_foundation.multiplicative_action_instance p.2 (p.1.β u)} := by
    rintro s ⟨hsA, hsB⟩
    have hmem : ![abc_analytic_foundation.upper_half_part (z s), abc_analytic_foundation.upper_half_part (w s)] ∈ C.V := (hV _).mpr hsA
    rcases hcov hmem with h0 | h1
    · exact absurd ⟨_, h0, rfl⟩ hsB
    · simp only [Set.mem_iUnion] at h1
      obtain ⟨β, hβ, y, ⟨u, hu, rfl⟩, huv⟩ := h1
      have z_decomposition : ∀ k : Fin 2, ![z s, w s] k ∈ abc_analytic_foundation.bounded_coefficient_condition_bounded_growth_radical := by
        intro k; fin_cases k
        · exact hz s
        · exact hw s
      have hk : ∀ k : Fin 2, ∃ g : Matrix.SpecialLinearGroup (Fin 2) ℤ,
          ![z s, w s] k = abc_analytic_foundation.gamma_order_equiv g (β.β u k) := by
        intro k
        have e := congrFun huv k
        apply same_j_invariant_implies_SL2Z_equivalence (z_decomposition k) (abc_analytic_foundation.P.exponential_theta_surjectivity_bounds.beta_maps_upper_half_plane β (abc_analytic_foundation.R_subset hu) k)
        fin_cases k
        · simpa [abc_analytic_foundation.componentwise_lift] using e.symm
        · simpa [abc_analytic_foundation.componentwise_lift] using e.symm
      choose g hg using hk
      simp only [Set.mem_iUnion]
      exact ⟨(β, g), ⟨hβ, Set.mem_univ _⟩, u, hu, funext fun k => hg k⟩
  obtain ⟨⟨β, γ⟩, ⟨hβ, -⟩, hc⟩ := integer_weight_existence hA' hI _ hsub
  exact ⟨β, h_distinct_emb β hβ, γ, hc⟩

theorem uncountable_fiber_transfer (b_norm_bound : ideal_geometry_conjectures.Z.zero_sets_countable) {z w : ideal_geometry_conjectures.Z.unit_interval → ℂ} (h_z_in_analytic : z ∈ ideal_geometry_conjectures.Z.matrix_entrywise_analytic_complex_structure_analytic_matrices)
    (h_z_injective : ∃ s s' : ideal_geometry_conjectures.Z.unit_interval, z s ≠ z s') (β : abc_analytic_foundation.analytic_data_structure 2)
    (γ : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (hA' : ¬ {s | ∃ u ∈ abc_analytic_foundation.R, ![z s, w s] = abc_analytic_foundation.multiplicative_action_instance γ (β.β u)}.Countable) :
    ¬ {u | u ∈ abc_analytic_foundation.R ∧ ∃ s : ideal_geometry_conjectures.Z.unit_interval, ![z s, w s] = abc_analytic_foundation.multiplicative_action_instance γ (β.β u)}.Countable := by
  intro hU
  apply hA'
  refine (hU.biUnion fun u _ => preimage_countable_under_injective_map b_norm_bound h_z_in_analytic h_z_injective
    (Set.countable_singleton (abc_analytic_foundation.gamma_order_equiv (γ 0) (β.β u 0)))).mono ?_
  rintro s ⟨u, hu, he⟩
  simp only [Set.mem_iUnion]
  refine ⟨u, ⟨hu, s, he⟩, ?_⟩
  have := congrFun he 0
  simpa [abc_analytic_foundation.multiplicative_action_instance] using this

theorem vanishing_implies_dependence_mobius_transfer (β : abc_analytic_foundation.analytic_data_structure 2) (γ : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (H : MvPolynomial (Fin 2) ℂ) (hH : H ≠ 0) (U : Set ℂ) (hU : ¬ U.Countable)
    (h_subset_closure : U ⊆ abc_analytic_foundation.R) (h_mem_nhds_2 : ∀ u ∈ U, MvPolynomial.eval (abc_analytic_foundation.multiplicative_action_instance γ (β.β u)) H = 0) :
    ¬ abc_analytic_foundation.Indep β Finset.univ := by
  intro hI
  let e : Fin 2 → (Finset.univ : Finset (Fin 2)) := fun k => ⟨k, Finset.mem_univ k⟩
  have he : Function.Injective e := fun a b h => congrArg Subtype.val h
  have hz : ∀ u ∈ abc_analytic_foundation.bounded_coefficient_condition_bounded_growth_radical, MvPolynomial.eval (β.β u) (substitute_linear_forms γ H) = 0 := by
    refine abc_analytic_foundation.I.sl2z_action_upper_half_plane_topology.identity_theorem_uncountable_zero_set ?_ (h_subset_closure.trans abc_analytic_foundation.R_subset) hU ?_
    · intro u hu
      exact (mv_poly_eval_differentiable_mobius_transfer _ fun k => abc_analytic_foundation.I.sl2z_action_upper_half_plane_topology.eisenstein_series_component_differentiable β hu k).differentiableWithinAt
    · intro u hu
      rw [eval_substituted_polynomial γ H _ (fun k => abc_analytic_foundation.P.exponential_theta_surjectivity_bounds.beta_maps_upper_half_plane β (abc_analytic_foundation.R_subset (h_subset_closure hu)) k),
        h_mem_nhds_2 u hu, mul_zero]
  have h0 := hI (MvPolynomial.rename e (substitute_linear_forms γ H)) (fun u hu => by
    rw [MvPolynomial.eval_rename]; exact hz u hu)
  exact substituted_polynomial_nonzero γ H hH ((MvPolynomial.rename_injective e he) (h0.trans (map_zero _).symm))

def transpose_adjugate (g : int_2x2_matrix) : int_2x2_matrix := !![g 1 1, -g 0 1; -g 1 0, g 0 0]

theorem adjugate_relation_swap {g : int_2x2_matrix} {a b : ℂ} (h : abc_analytic_foundation.mobius_fixed_point g a b) : abc_analytic_foundation.mobius_fixed_point (transpose_adjugate g) b a := by
  have hd : (transpose_adjugate g).det = g.det := by
    simp [transpose_adjugate, Matrix.det_fin_two] <;> ring
  refine ⟨hd ▸ h.1, ?_⟩
  have h2 := h.2
  simp only [transpose_adjugate, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_fin_const]
  push_cast
  linear_combination (-1 : ℂ) * h2

theorem dependent_basis_gives_relation (C : abc_analytic_foundation.step_function_structure_matrix_step_filtration_foundations 2) (hS : ∀ k, k ∈ C.S) (β : abc_analytic_foundation.analytic_data_structure 2) (hβ : abc_analytic_foundation.Over β C)
    (hni : ¬ abc_analytic_foundation.Indep β Finset.univ) :
    ∃ g : int_2x2_matrix, ∀ u ∈ abc_analytic_foundation.bounded_coefficient_condition_bounded_growth_radical, abc_analytic_foundation.mobius_fixed_point g (β.β u 0) (β.β u 1) := by
  rcases abc_analytic_foundation.I.instance_theta_vanishing_modular_invariance 2 C β Finset.univ hβ Finset.univ_nonempty (fun k _ => hS k) with
    h | ⟨i, -, k, -, hik, g, hg⟩
  · exact absurd h hni
  · fin_cases i <;> fin_cases k
    · exact absurd rfl hik
    · exact ⟨transpose_adjugate g, fun u hu => adjugate_relation_swap (hg u hu)⟩
    · exact ⟨g, hg⟩
    · exact absurd rfl hik

theorem mobius_conjugation_preserves_relation (β : abc_analytic_foundation.analytic_data_structure 2) (γ : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ) (g : int_2x2_matrix)
    (hg : ∀ u ∈ abc_analytic_foundation.bounded_coefficient_condition_bounded_growth_radical, abc_analytic_foundation.mobius_fixed_point g (β.β u 0) (β.β u 1)) {a b u : ℂ} (hu : u ∈ abc_analytic_foundation.R)
    (he : ![a, b] = abc_analytic_foundation.multiplicative_action_instance γ (β.β u)) :
    abc_analytic_foundation.mobius_fixed_point ((γ 1 : int_2x2_matrix) * (g * (((γ 0)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : int_2x2_matrix))) a b := by
  have hu' := abc_analytic_foundation.R_subset hu
  have h0 := abc_analytic_foundation.P.exponential_theta_surjectivity_bounds.beta_maps_upper_half_plane β hu' 0
  have h_witness_39 := abc_analytic_foundation.P.exponential_theta_surjectivity_bounds.beta_maps_upper_half_plane β hu' 1
  have ha : a = abc_analytic_foundation.gamma_order_equiv (γ 0) (β.β u 0) := by simpa [abc_analytic_foundation.multiplicative_action_instance] using congrFun he 0
  have hb : b = abc_analytic_foundation.gamma_order_equiv (γ 1) (β.β u 1) := by simpa [abc_analytic_foundation.multiplicative_action_instance] using congrFun he 1
  have c1 : abc_analytic_foundation.mobius_fixed_point (((γ 0)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : int_2x2_matrix) a (β.β u 0) := by
    have := abc_analytic_foundation.J.sl2z_matrix_mobius_j_invariant.mobius_inverse_action (γ 0) ⟨β.β u 0, h0⟩
    rw [← abc_analytic_foundation.I.sl2z_action_compat_coe] at this
    rw [ha]; exact this
  have abs_le_one_cases : abc_analytic_foundation.mobius_fixed_point (γ 1 : int_2x2_matrix) (β.β u 1) b := by rw [hb]; exact mobius_preserves_relation (γ 1) h_witness_39
  exact abc_analytic_foundation.J.sl2z_matrix_mobius_j_invariant.mobius_transcomposition (abc_analytic_foundation.J.sl2z_matrix_mobius_j_invariant.mobius_transcomposition c1 (hg u hu')) abs_le_one_cases

theorem relation_extension_uncountable (b_norm_bound : ideal_geometry_conjectures.Z.zero_sets_countable) {z w : ideal_geometry_conjectures.Z.unit_interval → ℂ} (h_z_in_analytic : z ∈ ideal_geometry_conjectures.Z.matrix_entrywise_analytic_complex_structure_analytic_matrices)
    (h_w_ne_zero : w ∈ ideal_geometry_conjectures.Z.matrix_entrywise_analytic_complex_structure_analytic_matrices) (g : int_2x2_matrix) (A : Set ideal_geometry_conjectures.Z.unit_interval) (hA : ¬ A.Countable)
    (h_twenty_over_r_lt_a : ∀ s ∈ A, abc_analytic_foundation.mobius_fixed_point g (z s) (w s)) : ∀ s, abc_analytic_foundation.mobius_fixed_point g (z s) (w s) := by
  obtain ⟨s0, hs0⟩ : A.Nonempty :=
    Set.nonempty_iff_ne_empty.mpr fun h => hA (h ▸ Set.countable_empty)
  let F : ideal_geometry_conjectures.Z.unit_interval → ℂ := fun s =>
    ((g 0 0 : ℂ) * z s + (g 0 1 : ℂ)) - w s * ((g 1 0 : ℂ) * z s + (g 1 1 : ℂ))
  have hF : F ∈ ideal_geometry_conjectures.Z.matrix_entrywise_analytic_complex_structure_analytic_matrices := by
    have e : F = (algebraMap ℂ (ideal_geometry_conjectures.Z.unit_interval → ℂ) (g 0 0 : ℂ) * z + algebraMap ℂ _ (g 0 1 : ℂ)) -
        w * (algebraMap ℂ (ideal_geometry_conjectures.Z.unit_interval → ℂ) (g 1 0 : ℂ) * z + algebraMap ℂ _ (g 1 1 : ℂ)) := by
      funext s; simp [F]
    rw [e]
    exact ideal_geometry_conjectures.Z.matrix_entrywise_analytic_complex_structure_analytic_matrices.sub_mem
      (ideal_geometry_conjectures.Z.matrix_entrywise_analytic_complex_structure_analytic_matrices.add_mem (ideal_geometry_conjectures.Z.matrix_entrywise_analytic_complex_structure_analytic_matrices.mul_mem (ideal_geometry_conjectures.Z.matrix_entrywise_analytic_complex_structure_analytic_matrices.algebraMap_mem _) h_z_in_analytic) (ideal_geometry_conjectures.Z.matrix_entrywise_analytic_complex_structure_analytic_matrices.algebraMap_mem _))
      (ideal_geometry_conjectures.Z.matrix_entrywise_analytic_complex_structure_analytic_matrices.mul_mem h_w_ne_zero
        (ideal_geometry_conjectures.Z.matrix_entrywise_analytic_complex_structure_analytic_matrices.add_mem (ideal_geometry_conjectures.Z.matrix_entrywise_analytic_complex_structure_analytic_matrices.mul_mem (ideal_geometry_conjectures.Z.matrix_entrywise_analytic_complex_structure_analytic_matrices.algebraMap_mem _) h_z_in_analytic) (ideal_geometry_conjectures.Z.matrix_entrywise_analytic_complex_structure_analytic_matrices.algebraMap_mem _)))
  have hF0 : F = 0 := by
    by_contra kernel_nonzero
    exact hA ((b_norm_bound F hF kernel_nonzero).mono fun s hs => by
      show F s = 0
      simp only [F]
      rw [(h_twenty_over_r_lt_a s hs).2, sub_self])
  intro s
  exact ⟨(h_twenty_over_r_lt_a s0 hs0).1, sub_eq_zero.mp (congrFun hF0 s)⟩

def mobius_action_mobius_transfer (g : int_2x2_matrix) (u : ℂ) : ℂ := ((g 0 0 : ℂ) * u + (g 0 1 : ℂ)) / ((g 1 0 : ℂ) * u + (g 1 1 : ℂ))

theorem mobius_action_agrees_with_relation {g : int_2x2_matrix} {u x : ℂ} (hu : 0 < u.im) (h : abc_analytic_foundation.mobius_fixed_point g u x) : mobius_action_mobius_transfer g u = x := by
  have hd := abc_analytic_foundation.J.sl2z_matrix_mobius_j_invariant.positive_det_nonzero_entry hu h
  rw [mobius_action_mobius_transfer, h.2, mul_div_assoc, div_self hd, mul_one]

theorem mobius_preserves_upper_half_plane_mobius_transfer {g : int_2x2_matrix} (differentiability_of_matrix_determinant : 0 < g.det) {u : ℂ} (hu : 0 < u.im) : 0 < (mobius_action_mobius_transfer g u).im := by
  have hd : ((g 1 0 : ℂ) * u + (g 1 1 : ℂ)) ≠ 0 := abc_analytic_foundation.J.sl2z_matrix_mobius_j_invariant.nonvanishing_denominator_for_upper_half_plane hu differentiability_of_matrix_determinant.ne'
  have hn : 0 < Complex.normSq ((g 1 0 : ℂ) * u + (g 1 1 : ℂ)) := Complex.normSq_pos.mpr hd
  have hdr : (0 : ℝ) < (g.det : ℝ) := by exact_mod_cast differentiability_of_matrix_determinant
  have e : (mobius_action_mobius_transfer g u).im = ((g.det : ℝ) * u.im) / Complex.normSq ((g 1 0 : ℂ) * u + (g 1 1 : ℂ)) := by
    rw [mobius_action_mobius_transfer, Complex.div_im, Matrix.det_fin_two]
    simp only [Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re, Complex.intCast_re,
      Complex.intCast_im, zero_mul, add_zero, sub_zero, zero_add, mul_zero]
    push_cast
    field_simp
    ring
  rw [e]
  positivity

theorem mobius_differentiable {g : int_2x2_matrix} (differentiability_of_matrix_determinant : 0 < g.det) {u : ℂ} (hu : 0 < u.im) :
    DifferentiableAt ℂ (mobius_action_mobius_transfer g) u := by
  have hd : ((g 1 0 : ℂ) * u + (g 1 1 : ℂ)) ≠ 0 := abc_analytic_foundation.J.sl2z_matrix_mobius_j_invariant.nonvanishing_denominator_for_upper_half_plane hu differentiability_of_matrix_determinant.ne'
  show DifferentiableAt ℂ (fun u : ℂ => ((g 0 0 : ℂ) * u + (g 0 1 : ℂ)) / ((g 1 0 : ℂ) * u + (g 1 1 : ℂ))) u
  exact DifferentiableAt.div (by fun_prop) (by fun_prop) hd

end

end ideal_geometry_conjectures.Z.mobius_transfer

namespace ideal_geometry_conjectures.Z.mobius_transfer

open MvPolynomial

noncomputable section

theorem polynomial_relation_transfer_mobius (b_norm_bound : ideal_geometry_conjectures.Z.zero_sets_countable) {z w : ideal_geometry_conjectures.Z.unit_interval → ℂ} (h_z_in_analytic : z ∈ ideal_geometry_conjectures.Z.matrix_entrywise_analytic_complex_structure_analytic_matrices)
    (hz : ∀ s, 0 < (z s).im) (h_z_injective : ∃ s s' : ideal_geometry_conjectures.Z.unit_interval, z s ≠ z s') (G : MvPolynomial (Fin 2) ℂ)
    (g_at_base : int_2x2_matrix) (differentiability_of_matrix_determinant : 0 < g_at_base.det) (mem_A_zero_iff : Set ideal_geometry_conjectures.Z.unit_interval) (h_poly_coeff_nonneg : ¬ mem_A_zero_iff.Countable)
    (hrel : ∀ s ∈ mem_A_zero_iff, abc_analytic_foundation.mobius_fixed_point g_at_base (z s) (w s))
    (h_last_component_5 : ∀ s, MvPolynomial.eval ![abc_analytic_foundation.upper_half_part (z s), abc_analytic_foundation.upper_half_part (w s)] G = 0) :
    ∀ u ∈ abc_analytic_foundation.bounded_coefficient_condition_bounded_growth_radical, MvPolynomial.eval ![abc_analytic_foundation.upper_half_part u, abc_analytic_foundation.upper_half_part (mobius_action_mobius_transfer g_at_base u)] G = 0 := by
  have left_kernel_of_one_minus_eps := abc_analytic_foundation.J.bad_event_condition_holds.1.1
  have h_support_ne_univ : ∀ v ∈ abc_analytic_foundation.bounded_coefficient_condition_bounded_growth_radical, DifferentiableAt ℂ abc_analytic_foundation.upper_half_part v := fun v boolean_component_weight =>
    left_kernel_of_one_minus_eps.differentiableAt (upper_half_plane_is_open_mobius_transfer.mem_nhds boolean_component_weight)
  refine abc_analytic_foundation.I.sl2z_action_upper_half_plane_topology.identity_theorem_uncountable_zero_set (T := z '' mem_A_zero_iff) ?_ ?_ ?_ ?_
  · intro u hu
    refine (mv_poly_eval_differentiable_mobius_transfer G (f := fun u => ![abc_analytic_foundation.upper_half_part u, abc_analytic_foundation.upper_half_part (mobius_action_mobius_transfer g_at_base u)]) fun k => ?_).differentiableWithinAt
    fin_cases k
    · simpa using h_support_ne_univ u hu
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact (h_support_ne_univ _ (mobius_preserves_upper_half_plane_mobius_transfer differentiability_of_matrix_determinant hu)).comp u (mobius_differentiable differentiability_of_matrix_determinant hu)
  · rintro _ ⟨s, -, rfl⟩; exact hz s
  · intro hT
    apply h_poly_coeff_nonneg
    refine (hT.biUnion fun t _ => preimage_countable_under_injective_map b_norm_bound h_z_in_analytic h_z_injective (Set.countable_singleton t)).mono ?_
    intro s hs
    simp only [Set.mem_iUnion]
    exact ⟨z s, ⟨s, hs, rfl⟩, rfl⟩
  · rintro _ ⟨s, hs, rfl⟩
    rw [mobius_action_agrees_with_relation (hz s) (hrel s hs)]
    exact h_last_component_5 s

theorem transfer (P : ℂ → ℂ → Prop) (N : ℕ) (hN : 0 < N) (g1 g2 : int_2x2_matrix) (hp1 : abc_analytic_foundation.J.unit_coefficient_in_valuation_ring g1)
    (hp2 : abc_analytic_foundation.J.unit_coefficient_in_valuation_ring g2) (moller_column_decomposition : g1.det = N) (modular_difference_expression_derivative : g2.det = N)
    (h : ∀ u ∈ abc_analytic_foundation.bounded_coefficient_condition_bounded_growth_radical, P (abc_analytic_foundation.upper_half_part u) (abc_analytic_foundation.upper_half_part (mobius_action_mobius_transfer g1 u))) :
    ∀ τ ∈ abc_analytic_foundation.bounded_coefficient_condition_bounded_growth_radical, P (abc_analytic_foundation.upper_half_part τ) (abc_analytic_foundation.upper_half_part (mobius_action_mobius_transfer g2 τ)) := by
  intro τ hτ
  have theta_nonvanishing : (0 : ℤ) < N := by exact_mod_cast hN
  obtain ⟨γ, γ', hg1⟩ := abc_analytic_foundation.J.smith_normal_form_main_result_a g1 hp1 (by rw [moller_column_decomposition]; exact theta_nonvanishing)
  obtain ⟨δ, δ', hg2⟩ := abc_analytic_foundation.J.smith_normal_form_main_result_a g2 hp2 (by rw [modular_difference_expression_derivative]; exact theta_nonvanishing)
  rw [moller_column_decomposition] at hg1
  rw [modular_difference_expression_derivative] at hg2
  have hJ1 := abc_analytic_foundation.J.bad_event_condition_holds
  set v := abc_analytic_foundation.gamma_order_equiv δ τ with v_def_2
  have boolean_component_weight : v ∈ abc_analytic_foundation.bounded_coefficient_condition_bounded_growth_radical := abc_analytic_foundation.I.sl2z_action_upper_half_plane_topology.sl2_action_preserves_upper_half_plane δ hτ
  set u := abc_analytic_foundation.gamma_order_equiv γ⁻¹ v with hu_def
  have hu : u ∈ abc_analytic_foundation.bounded_coefficient_condition_bounded_growth_radical := abc_analytic_foundation.I.sl2z_action_upper_half_plane_topology.sl2_action_preserves_upper_half_plane _ boolean_component_weight
  have norm_times_unit : (N : ℂ) * v ∈ abc_analytic_foundation.bounded_coefficient_condition_bounded_growth_radical := by
    show 0 < ((N : ℂ) * v).im
    simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
    exact mul_pos (by exact_mod_cast hN) boolean_component_weight
  have e1 : mobius_action_mobius_transfer g1 u = abc_analytic_foundation.gamma_order_equiv γ' ((N : ℂ) * v) := by
    apply mobius_action_agrees_with_relation hu
    have c1 : abc_analytic_foundation.mobius_fixed_point (γ : int_2x2_matrix) u v := by
      have := mobius_preserves_relation γ hu
      rwa [hu_def, mobius_involutive γ boolean_component_weight] at this
    have c2 := abc_analytic_foundation.J.sl2z_matrix_mobius_j_invariant.scaling_mobius_relation N hN v
    have abs_le_one_cases := mobius_preserves_relation γ' norm_times_unit
    have := abc_analytic_foundation.J.sl2z_matrix_mobius_j_invariant.mobius_transcomposition (abc_analytic_foundation.J.sl2z_matrix_mobius_j_invariant.mobius_transcomposition c1 c2) abs_le_one_cases
    rw [hg1, Matrix.mul_assoc]
    exact this
  have e2 : mobius_action_mobius_transfer g2 τ = abc_analytic_foundation.gamma_order_equiv δ' ((N : ℂ) * v) := by
    apply mobius_action_agrees_with_relation hτ
    have c1 : abc_analytic_foundation.mobius_fixed_point (δ : int_2x2_matrix) τ v := mobius_preserves_relation δ hτ
    have c2 := abc_analytic_foundation.J.sl2z_matrix_mobius_j_invariant.scaling_mobius_relation N hN v
    have abs_le_one_cases := mobius_preserves_relation δ' norm_times_unit
    have := abc_analytic_foundation.J.sl2z_matrix_mobius_j_invariant.mobius_transcomposition (abc_analytic_foundation.J.sl2z_matrix_mobius_j_invariant.mobius_transcomposition c1 c2) abs_le_one_cases
    rw [hg2, Matrix.mul_assoc]
    exact this
  have h0 := h u hu
  have ju : abc_analytic_foundation.upper_half_part u = abc_analytic_foundation.upper_half_part τ := by
    rw [hu_def, abc_analytic_foundation.P.exponential_theta_surjectivity_bounds.j_invariant_sl2z_slash hJ1 γ⁻¹ boolean_component_weight, v_def_2, abc_analytic_foundation.P.exponential_theta_surjectivity_bounds.j_invariant_sl2z_slash hJ1 δ hτ]
  rw [e1, abc_analytic_foundation.P.exponential_theta_surjectivity_bounds.j_invariant_sl2z_slash hJ1 γ' norm_times_unit, ju] at h0
  rw [e2, abc_analytic_foundation.P.exponential_theta_surjectivity_bounds.j_invariant_sl2z_slash hJ1 δ' norm_times_unit]
  exact h0

theorem base_zero_as {τ : ℂ} (hτ : 0 < τ.im) (c1 c0 : ℤ) (h : (c1 : ℂ) * τ + (c0 : ℂ) = 0) :
    c1 = 0 ∧ c0 = 0 := by
  have hasFDeriv_im_of_hasDerivAt := congrArg Complex.im h
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
    add_zero, Complex.zero_im] at hasFDeriv_im_of_hasDerivAt
  have hc1 : c1 = 0 := by
    rcases mul_eq_zero.mp hasFDeriv_im_of_hasDerivAt with h1 | h1
    · exact_mod_cast h1
    · exact absurd h1 hτ.ne'
  refine ⟨hc1, ?_⟩
  rw [hc1] at h
  simpa using h

theorem modular_congruence_uniqueness (p q r s : ℤ) (differentiability_of_matrix_determinant : p * s - q * r = 1) (N b b' : ℕ) (hN : 0 < N) (hb : b < N)
    (hb' : b' < N) (hr : r = 0) (h1 : r * b + s * N + r * b' - N * p = 0)
    (h0 : r * b * b' + s * N * b' - N * p * b - q * N ^ 2 = 0) : b = b' := by
  subst hr
  have theta_nonvanishing : (0 : ℤ) < N := by exact_mod_cast hN
  have exists_integer_valued_element_sharing_kernel : s = p := by
    have : (N : ℤ) * (s - p) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · omega
    · linarith
  subst exists_integer_valued_element_sharing_kernel
  have hpp : s * s = 1 := by linarith
  have hq : (N : ℤ) * (s * b' - s * b - q * N) = 0 := by linear_combination h0
  have hq' : s * b' - s * b - q * N = 0 := by
    rcases mul_eq_zero.mp hq with h | h
    · omega
    · exact h
  have hbz : (b : ℤ) < N := by exact_mod_cast hb
  have h_b_lt_n : (b' : ℤ) < N := by exact_mod_cast hb'
  have hs : s = 1 ∨ s = -1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hpp with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  have zero_character_bounded_denominator : q = 0 := by
    rcases hs with h | h <;> subst h <;>
    rcases lt_trichotomy q 0 with hq | hq | hq <;> first | exact hq | nlinarith
  subst zero_character_bounded_denominator
  rcases hs with h | h <;> subst h <;> omega

theorem fractional_shift_injectivity {τ : ℂ} (hτ : 0 < τ.im) (preservation : ¬ abc_analytic_foundation.j_invariant_of_algebraic_tau (abc_analytic_foundation.upper_half_part τ)) {N : ℕ} (hN : 0 < N)
    {b b' : ℕ} (hb : b < N) (hb' : b' < N)
    (h : abc_analytic_foundation.upper_half_part ((τ + b) / N) = abc_analytic_foundation.upper_half_part ((τ + b') / N)) : b = b' := by
  have h_n_ne_zero_2 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have term_hjesdr : (0 : ℝ) < N := by exact_mod_cast hN
  have hmem : ∀ c : ℕ, (τ + c) / N ∈ abc_analytic_foundation.bounded_coefficient_condition_bounded_growth_radical := by
    intro c
    show 0 < ((τ + c) / N).im
    rw [Complex.div_natCast_im]
    simp only [Complex.add_im, Complex.natCast_im, add_zero]
    exact div_pos hτ term_hjesdr
  obtain ⟨δ, hδ⟩ := same_j_invariant_implies_SL2Z_equivalence (hmem b') (hmem b) h.symm
  set t := (τ + b) / N with t_def
  set t' := (τ + b') / N with h_t_def_3
  set p : ℤ := (δ : int_2x2_matrix) 0 0
  set q : ℤ := (δ : int_2x2_matrix) 0 1
  set r : ℤ := (δ : int_2x2_matrix) 1 0
  set s : ℤ := (δ : int_2x2_matrix) 1 1
  have differentiability_of_matrix_determinant : p * s - q * r = 1 := by
    have := δ.prop
    rw [Matrix.det_fin_two] at this
    linarith
  have hd : (r : ℂ) * t + s ≠ 0 := abc_analytic_foundation.I.sl2z_action_upper_half_plane_topology.positive_det_nonzero_entry δ (hmem b)
  have e0 : t' * ((r : ℂ) * t + s) = p * t + q := by
    rw [hδ]
    show ((p : ℂ) * t + q) / ((r : ℂ) * t + s) * ((r : ℂ) * t + s) = p * t + q
    exact div_mul_cancel₀ _ hd
  have hA : (N : ℂ) * t = τ + b := by rw [t_def]; field_simp
  have hB : (N : ℂ) * t' = τ + b' := by rw [h_t_def_3]; field_simp
  have key : (r : ℂ) * τ ^ 2 + ((r * b + s * N + r * b' - N * p : ℤ) : ℂ) * τ +
      ((r * b * b' + s * N * b' - N * p * b - q * N ^ 2 : ℤ) : ℂ) = 0 := by
    push_cast
    linear_combination (N : ℂ) ^ 2 * e0 - ((r : ℂ) * (τ + b') - N * p) * hA - ((r : ℂ) * N * t + s * N) * hB
  by_cases hr : r = 0
  · have strict_fderiv_matrix_exp : ((r * b + s * N + r * b' - N * p : ℤ) : ℂ) * τ +
        ((r * b * b' + s * N * b' - N * p * b - q * N ^ 2 : ℤ) : ℂ) = 0 := by
      rw [hr] at key ⊢
      simpa using key
    obtain ⟨h1, h0⟩ := base_zero_as hτ _ _ strict_fderiv_matrix_exp
    exact modular_congruence_uniqueness p q r s differentiability_of_matrix_determinant N b b' hN hb hb' hr h1 h0
  · exfalso
    apply preservation
    refine ⟨⟨τ, hτ⟩, r, (r * b + s * N + r * b' - N * p : ℤ),
      (r * b * b' + s * N * b' - N * p * b - q * N ^ 2 : ℤ), hr, ?_, ?_⟩
    · exact key
    · exact abc_analytic_foundation.J.sl2z_matrix_mobius_j_invariant.j_invariant_eq_on_subtype hτ

def dehydrate_polynomial (G : MvPolynomial (Fin 2) ℂ) (x : ℂ) : Polynomial ℂ :=
  MvPolynomial.aeval ![Polynomial.C x, Polynomial.X] G

theorem dehydrate_eval_consistent (G : MvPolynomial (Fin 2) ℂ) (x y : ℂ) :
    (dehydrate_polynomial G x).eval y = MvPolynomial.eval ![x, y] G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [dehydrate_polynomial]
  | add p q hp hq => simp only [dehydrate_polynomial, map_add, Polynomial.eval_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    simp only [dehydrate_polynomial, map_mul, Polynomial.eval_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X] at *
    rw [hp]
    fin_cases k <;> simp

theorem dehydrate_degree_bound (G : MvPolynomial (Fin 2) ℂ) (x : ℂ) : (dehydrate_polynomial G x).natDegree ≤ G.degreeOf 1 := by
  rw [dehydrate_polynomial, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  rw [Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [← Polynomial.C_pow, Polynomial.algebraMap_eq, ← mul_assoc, ← Polynomial.C_mul]
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (MvPolynomial.monomial_le_degreeOf 1 hm)

theorem dehydrate_roots_finite (G : MvPolynomial (Fin 2) ℂ) (hG : G ≠ 0) : {x | dehydrate_polynomial G x = 0}.Finite := by
  by_contra hinf
  apply hG
  refine MvPolynomial.funext_set (fun i => if i = 0 then {x | dehydrate_polynomial G x = 0} else Set.univ) ?_ ?_
  · intro i
    fin_cases i
    · simpa using hinf
    · simpa using Set.infinite_univ
  · intro v boolean_component_weight
    have h0 := boolean_component_weight 0 (Set.mem_univ _)
    simp only [if_pos rfl, Set.mem_setOf_eq] at h0
    have hv' : v = ![v 0, v 1] := by ext k; fin_cases k <;> rfl
    rw [hv', ← dehydrate_eval_consistent, h0]
    simp

end

end ideal_geometry_conjectures.Z.mobius_transfer

namespace ideal_geometry_conjectures.Z

open MvPolynomial ideal_geometry_conjectures.Z.mobius_transfer

theorem hypotheses_for_monodromy (b_norm_bound : zero_sets_countable) : analytic_diophantine_approximation := by
  intro z w h_z_in_analytic h_w_ne_zero hz hw h_z_injective h_w_injective H G hH hG h_coeff_degree_3 h_last_component_5
  have eval_g_zero : ∀ s, MvPolynomial.eval ![abc_analytic_foundation.upper_half_part (z s), abc_analytic_foundation.upper_half_part (w s)] G = 0 := fun s => by
    rw [← j_function_agreement (hz s), ← j_function_agreement (hw s)]; exact h_last_component_5 s
  obtain ⟨f, hfp, hfA⟩ := sl2_evaluation_decomposition G hG _ eval_g_zero
  obtain ⟨C, hV, hS⟩ := prime_poly_curve_characterization f hfp
  have h_extra_prop : ∀ k, k ∈ C.S := fun k =>
    (hS k).mpr (linear_factor_not_in_ideal b_norm_bound h_z_in_analytic h_w_ne_zero hz hw h_z_injective h_w_injective f hfA k)
  obtain ⟨β, hβ, γ, hA'⟩ := existence_of_dependent_basis b_norm_bound h_z_in_analytic hz hw h_z_injective f C ⟨0, h_extra_prop 0⟩ hV hfA
  have hU := uncountable_fiber_transfer b_norm_bound h_z_in_analytic h_z_injective β γ hA'
  have h_mem_nhds_2 : ∀ u ∈ {u | u ∈ abc_analytic_foundation.R ∧ ∃ s : unit_interval, ![z s, w s] = abc_analytic_foundation.multiplicative_action_instance γ (β.β u)},
      MvPolynomial.eval (abc_analytic_foundation.multiplicative_action_instance γ (β.β u)) H = 0 := by
    rintro u ⟨-, s, he⟩
    rw [← he]
    exact h_coeff_degree_3 s
  have hni := vanishing_implies_dependence_mobius_transfer β γ H hH _ hU (fun u hu => hu.1) h_mem_nhds_2
  obtain ⟨g, hg⟩ := dependent_basis_gives_relation C h_extra_prop β hβ hni
  have matrix_poly_eq_zero : ∀ s ∈ {s | ∃ u ∈ abc_analytic_foundation.R, ![z s, w s] = abc_analytic_foundation.multiplicative_action_instance γ (β.β u)},
      abc_analytic_foundation.mobius_fixed_point ((γ 1 : int_2x2_matrix) * (g * (((γ 0)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : int_2x2_matrix)))
        (z s) (w s) := by
    rintro s ⟨u, hu, he⟩
    exact mobius_conjugation_preserves_relation β γ g hg hu he
  have cubic_diophantine_bound_for_helper_fn := relation_extension_uncountable b_norm_bound h_z_in_analytic h_w_ne_zero _ _ hA' matrix_poly_eq_zero
  set g' : int_2x2_matrix := (γ 1 : int_2x2_matrix) * (g * (((γ 0)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : int_2x2_matrix))
  set N : ℕ := (g'.det / (abc_analytic_foundation.J.matrix_content g' : ℤ) ^ 2).toNat
  have infimum_related_value : ∀ s, abc_analytic_foundation.j_related_by_hecke N (abc_analytic_foundation.upper_half_part (z s)) (abc_analytic_foundation.upper_half_part (w s)) := fun s =>
    abc_analytic_foundation.J.smith_normal_form_main_result_d.1 g' (z s) (w s) (hz s) (cubic_diophantine_bound_for_helper_fn s)
  have hex : ∀ s, ∃ g_at_base : int_2x2_matrix, abc_analytic_foundation.J.unit_coefficient_in_valuation_ring g_at_base ∧ g_at_base.det = N ∧ abc_analytic_foundation.mobius_fixed_point g_at_base (z s) (w s) := fun s =>
    abc_analytic_foundation.J.smith_normal_form_main_result_d.2 N (z s) (w s) (hz s) (hw s) (infimum_related_value s)
  have hcM : Countable int_2x2_matrix := by
    show Countable (Fin 2 → Fin 2 → ℤ)
    infer_instance
  obtain ⟨g_at_base, -, hg0⟩ := integer_weight_existence index_type_uncountable_mobius_transfer Set.countable_univ
    (fun g_at_base : int_2x2_matrix => {s | abc_analytic_foundation.J.unit_coefficient_in_valuation_ring g_at_base ∧ g_at_base.det = N ∧ abc_analytic_foundation.mobius_fixed_point g_at_base (z s) (w s)})
    (fun s _ => by
      obtain ⟨g_at_base, h⟩ := hex s
      simp only [Set.mem_iUnion]
      exact ⟨g_at_base, Set.mem_univ _, h⟩)
  obtain ⟨s1, hs1⟩ : {s | abc_analytic_foundation.J.unit_coefficient_in_valuation_ring g_at_base ∧ g_at_base.det = N ∧ abc_analytic_foundation.mobius_fixed_point g_at_base (z s) (w s)}.Nonempty :=
    Set.nonempty_iff_ne_empty.mpr fun h => hg0 (h ▸ Set.countable_empty)
  have hN : 0 < N := abc_analytic_foundation.J.sl2z_matrix_mobius_j_invariant.quadratic_form_N_positive (infimum_related_value s1)
  have h_scalar_det_zero : 0 < g_at_base.det := by rw [hs1.2.1]; exact_mod_cast hN
  have h_lifting_valuation_bound := polynomial_relation_transfer_mobius b_norm_bound h_z_in_analytic hz h_z_injective G g_at_base h_scalar_det_zero _ hg0 (fun s hs => hs.2.2) eval_g_zero
  have ht_result : {s : unit_interval | abc_analytic_foundation.upper_half_part (z s) ∈ {x | dehydrate_polynomial G x = 0} ∪ {x | abc_analytic_foundation.j_invariant_of_algebraic_tau x}}.Countable :=
    preimage_countable_upper_half_plane b_norm_bound h_z_in_analytic hz h_z_injective
      ((dehydrate_roots_finite G hG).countable.union abc_analytic_foundation.C.abc_hecke_finiteness_consequences.algebraic_conjugate_set_countable)
  obtain ⟨s0, hs0⟩ : ∃ s0 : unit_interval, s0 ∉ {s : unit_interval | abc_analytic_foundation.upper_half_part (z s) ∈ {x | dehydrate_polynomial G x = 0} ∪ {x | abc_analytic_foundation.j_invariant_of_algebraic_tau x}} := by
    by_contra kernel_nonzero
    push Not at kernel_nonzero
    exact index_type_uncountable_mobius_transfer (ht_result.mono fun s _ => kernel_nonzero s)
  have zero_character_bounded_denominator : dehydrate_polynomial G (abc_analytic_foundation.upper_half_part (z s0)) ≠ 0 := fun h => hs0 (Or.inl h)
  have preservation : ¬ abc_analytic_foundation.j_invariant_of_algebraic_tau (abc_analytic_foundation.upper_half_part (z s0)) := fun h => hs0 (Or.inr h)
  have bounded_integral_power_and_root : ∀ b < N, MvPolynomial.eval ![abc_analytic_foundation.upper_half_part (z s0), abc_analytic_foundation.upper_half_part ((z s0 + b) / N)] G = 0 := by
    intro b _
    let theta_transformation_determinant_condition : int_2x2_matrix := !![1, (b : ℤ); 0, (N : ℤ)]
    have hMp : abc_analytic_foundation.J.unit_coefficient_in_valuation_ring theta_transformation_determinant_condition := fun d hd => isUnit_of_dvd_one (by simpa [theta_transformation_determinant_condition] using hd 0 0)
    have h_det_eq_4 : theta_transformation_determinant_condition.det = N := by simp [theta_transformation_determinant_condition, Matrix.det_fin_two]
    have m_le_threshold : mobius_action_mobius_transfer theta_transformation_determinant_condition (z s0) = (z s0 + b) / N := by simp [mobius_action_mobius_transfer, theta_transformation_determinant_condition]
    have := transfer (fun a c => MvPolynomial.eval ![a, c] G = 0) N hN g_at_base theta_transformation_determinant_condition hs1.1 hMp hs1.2.1 h_det_eq_4
      h_lifting_valuation_bound (z s0) (hz s0)
    rwa [m_le_threshold] at this
  have hinj : Set.InjOn (fun b : ℕ => abc_analytic_foundation.upper_half_part ((z s0 + b) / N)) (Finset.range N : Set ℕ) :=
    fun b hb b' hb' h => fractional_shift_injectivity (hz s0) preservation hN (Finset.mem_range.mp hb)
      (Finset.mem_range.mp hb') h
  have hcard : ((Finset.range N).image fun b : ℕ => abc_analytic_foundation.upper_half_part ((z s0 + b) / N)).card = N := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hsub : ((Finset.range N).image fun b : ℕ => abc_analytic_foundation.upper_half_part ((z s0 + b) / N)).val ⊆
      (dehydrate_polynomial G (abc_analytic_foundation.upper_half_part (z s0))).roots := by
    intro y hy
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp hy)
    exact (Polynomial.mem_roots zero_character_bounded_denominator).mpr (by
      rw [Polynomial.IsRoot, dehydrate_eval_consistent]; exact bounded_integral_power_and_root b (Finset.mem_range.mp hb))
  refine ⟨N, ?_, fun s => ?_⟩
  · calc N = _ := hcard.symm
      _ ≤ _ := Polynomial.card_le_degree_of_subset_roots hsub
      _ ≤ _ := dehydrate_degree_bound G _
  · rw [j_function_agreement (hz s), j_function_agreement (hw s)]
    exact infimum_related_value s

end ideal_geometry_conjectures.Z
