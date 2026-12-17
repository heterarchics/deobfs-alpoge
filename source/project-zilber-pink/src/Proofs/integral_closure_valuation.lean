import Proofs.valuation_height_reduction
import Proofs.valuation_subring_refinement

set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence
open Matrix matrix_quadratic_form_bounds.number_theoretic_transfer
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (over_element_in_subring integral_closure_with_rationals kernel_sub val eval_ring_hom_transcendence_valuation_bounds_3 presentation_data_descent_data_frobenius_lifting lattice_reindexing_linear_maps integer_matrix_properties)

section
variable {m n : ℕ} {L : Type} [Field L] [CharZero L] {S : Fin m → ℂ} {X Z N : ℕ} {T : Fin (n + 1) → L}
  {ξ : Fin m → L}

def PerfectoidData (E : IntermediateField (kernel_sub T) L) (ev : integral_closure_with_rationals T →+* ℂ) (w : ValuationSubring ℂ) : Subring L where
  carrier := {f | ∃ α ∈ over_element_in_subring T, α ∈ E ∧ w.valuation (val ev α) = 1 ∧ α * f ∈ over_element_in_subring T}
  mul_mem' := by
    rintro a b ⟨α, h1, h2, h3, h4⟩ ⟨β, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma, pair_four_eq_neg_2⟩
    refine ⟨α * β, mul_mem h1 matrix_right_inverse, mul_mem h2 matrix_left_inverse, ?_, ?_⟩
    · rw [linear_recurrence_and_polynomial_bounds.val_map_mul _ (linear_recurrence_and_polynomial_bounds.subset_transcendence_valuation_bounds h1) (linear_recurrence_and_polynomial_bounds.subset_transcendence_valuation_bounds matrix_right_inverse), map_mul, h3, unit_shift_lemma, one_mul]
    · rw [mul_mul_mul_comm]; exact mul_mem h4 pair_four_eq_neg_2
  add_mem' := by
    rintro a b ⟨α, h1, h2, h3, h4⟩ ⟨β, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma, pair_four_eq_neg_2⟩
    refine ⟨α * β, mul_mem h1 matrix_right_inverse, mul_mem h2 matrix_left_inverse, ?_, ?_⟩
    · rw [linear_recurrence_and_polynomial_bounds.val_map_mul _ (linear_recurrence_and_polynomial_bounds.subset_transcendence_valuation_bounds h1) (linear_recurrence_and_polynomial_bounds.subset_transcendence_valuation_bounds matrix_right_inverse), map_mul, h3, unit_shift_lemma, one_mul]
    · have : α * β * (a + b) = β * (α * a) + α * (β * b) := by ring
      rw [this]; exact add_mem (mul_mem matrix_right_inverse h4) (mul_mem h1 pair_four_eq_neg_2)
  one_mem' := ⟨1, one_mem _, one_mem _, by simp, by simpa using one_mem (over_element_in_subring T)⟩
  zero_mem' := ⟨1, one_mem _, one_mem _, by simp, by simpa using zero_mem (over_element_in_subring T)⟩
  neg_mem' := by
    rintro a ⟨α, h1, h2, h3, h4⟩
    exact ⟨α, h1, h2, h3, by rw [mul_neg]; exact neg_mem h4⟩
variable {E : IntermediateField (kernel_sub T) L} {ev : integral_closure_with_rationals T →+* ℂ} {w : ValuationSubring ℂ}

lemma integer_multiple_in_integral_closure {k : ℕ} (hk : w.valuation (k : ℂ) = 1) {f : L} (h : k * f ∈ over_element_in_subring T) : f ∈ PerfectoidData E ev w :=
  ⟨k, natCast_mem _ k, natCast_mem _ k, by rwa [linear_recurrence_and_polynomial_bounds.val_phi_nat_cast], h⟩
lemma ring_of_integers_in_integral_closure {f : L} (h : f ∈ over_element_in_subring T) : f ∈ PerfectoidData E ev w := integer_multiple_in_integral_closure (k := 1) (by simp) (by simpa using h)
lemma integral_closure_le_valuation_subring {O : ValuationSubring L} (hT : ∀ i, T i ∈ O) (h : bounded_prime_ideal T E ev w O) : PerfectoidData E ev w ≤ O.toSubring := by
  rintro f ⟨α, h1, h2, h3, h4⟩
  have a1 : O.valuation α = 1 := le_antisymm ((O.valuation_le_one_iff _).2 (linear_recurrence_and_polynomial_bounds.mem_iff_valuation_subring_transcendence_valuation_bounds_2.1 h1 O hT))
    (not_lt.1 fun c => (h α h1 h2 c).ne h3)
  have := (O.valuation_le_one_iff _).2 (linear_recurrence_and_polynomial_bounds.mem_iff_valuation_subring_transcendence_valuation_bounds_2.1 h4 O hT)
  rw [map_mul, a1, one_mul] at this
  exact (O.valuation_le_one_iff _).1 this
lemma valuation_inequality_from_factorization (h : presentation_data_descent_data_frobenius_lifting S X Z T ξ ev N) (hw : ∀ i, S i ∈ w) {f a b : L} (hf : f ∈ PerfectoidData E ev w) (ha : a ∈ integral_closure_with_rationals T)
    (hb : b ∈ integral_closure_with_rationals T) (e : f * b = a) : w.valuation (val ev a) ≤ w.valuation (val ev b) := by
  obtain ⟨α, h1, -, h3, h4⟩ := hf
  have : val ev (α * a) = val ev (α * f * b) := by rw [mul_assoc, e]
  rw [linear_recurrence_and_polynomial_bounds.val_map_mul _ (linear_recurrence_and_polynomial_bounds.subset_transcendence_valuation_bounds h1) ha, linear_recurrence_and_polynomial_bounds.val_map_mul _ (linear_recurrence_and_polynomial_bounds.subset_transcendence_valuation_bounds h4) hb] at this
  have t := congrArg w.valuation this
  rw [map_mul, map_mul, h3, one_mul] at t
  rw [t]; exact mul_le_of_le_one_left' (eval_pair_in h w hw h4)
lemma valuation_lt_one_transfer_valuation_gauss_sum_transcendence {O : ValuationSubring L} (hT : ∀ i, T i ∈ O) (h : bounded_prime_ideal T E ev w O) {f : L} (hf : f ∈ PerfectoidData E ev w)
    (hE : f ∈ E) (hq : f ∈ integral_closure_with_rationals T) (h0 : O.valuation f < 1) : w.valuation (val ev f) < 1 := by
  obtain ⟨α, h1, h2, h3, h4⟩ := hf
  have := h _ h4 (mul_mem h2 hE) (by
    rw [map_mul]
    exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (linear_recurrence_and_polynomial_bounds.mem_iff_valuation_subring_transcendence_valuation_bounds_2.1 h1 O hT))).trans_lt h0)
  rwa [linear_recurrence_and_polynomial_bounds.val_map_mul _ (linear_recurrence_and_polynomial_bounds.subset_transcendence_valuation_bounds h1) hq, map_mul, h3, one_mul] at this
lemma integral_closure_is_local_ring (h : presentation_data_descent_data_frobenius_lifting S X Z T ξ ev N) (hw : ∀ i, S i ∈ w) : IsLocalRing ↥(PerfectoidData E ev w ⊓ E.toSubring) := by
  have k : ∀ (f : ↥(PerfectoidData E ev w ⊓ E.toSubring)) α, α ∈ over_element_in_subring T → α ∈ E → α * f ∈ over_element_in_subring T →
      w.valuation (val ev (α * f)) = 1 → IsUnit f := fun f α h1 h2 h4 e => by
    have f_i_nonzero : (f : L) ≠ 0 := fun c => by simp [c] at e
    exact IsUnit.of_mul_eq_one ⟨(f : L)⁻¹, ⟨α * f, h4, mul_mem h2 f.2.2, e, by rwa [mul_inv_cancel_right₀ f_i_nonzero]⟩,
      E.inv_mem f.2.2⟩ (Subtype.ext (mul_inv_cancel₀ f_i_nonzero))
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun f => ?_
  obtain ⟨α, h1, h2, h3, h4⟩ := f.2.1
  rcases (eval_pair_in h w hw h4).eq_or_lt with e | e
  · exact .inl (k f α h1 h2 h4 e)
  · have : α * ((1 - f : ↥(PerfectoidData E ev w ⊓ E.toSubring)) : L) = α - α * f := by push_cast; ring
    refine .inr (k _ α h1 h2 (this ▸ sub_mem h1 h4) ?_)
    rw [this, linear_recurrence_and_polynomial_bounds.val_map_sub _ (linear_recurrence_and_polynomial_bounds.subset_transcendence_valuation_bounds h1) (linear_recurrence_and_polynomial_bounds.subset_transcendence_valuation_bounds h4), Valuation.map_sub_eq_of_lt_left _ (h3 ▸ e), h3]
lemma automorphism_fixes_generators (σ : L ≃ₐ[kernel_sub T] L) (i : Fin (n + 1)) : σ (T i) = T i :=
  σ.commutes ⟨T i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
lemma generators_in_valuation_subring {O : ValuationSubring L} (hO : linear_recurrence_and_polynomial_bounds.Over (eval_ring_hom_transcendence_valuation_bounds_3 T) (MvPolynomial.X 0) O) (i : Fin (n + 1)) : T i ∈ O := by
  simpa using (hO (MvPolynomial.X i)).1
lemma generators_in_mapped_valuation_subring {O : ValuationSubring L} (hO : linear_recurrence_and_polynomial_bounds.Over (eval_ring_hom_transcendence_valuation_bounds_3 T) (MvPolynomial.X 0) O) (σ : L ≃ₐ[kernel_sub T] L)
    (i : Fin (n + 1)) : T i ∈ filter_add_step O σ := by
  change σ (T i) ∈ O
  rw [automorphism_fixes_generators]; exact generators_in_valuation_subring hO i

variable [IsAlgClosed L] [FiniteDimensional (kernel_sub T) E] {O : ValuationSubring L}
lemma root_in_subring_closure_with_valuation (H : linear_recurrence_and_polynomial_bounds.base_case_congruence_lift) (h : presentation_data_descent_data_frobenius_lifting S X Z T ξ ev N) (hw : ∀ i, S i ∈ w) (hO : linear_recurrence_and_polynomial_bounds.Over (eval_ring_hom_transcendence_valuation_bounds_3 T) (MvPolynomial.X 0) O)
    {f : L} (hE : f ∈ E) {k : ℕ} (hf : T 0 ^ k * f ∈ PerfectoidData E ev w)
    (ht : ∀ σ : L ≃ₐ[kernel_sub T] L, bounded_prime_ideal T E ev w (filter_add_step O σ) → σ f ∈ O) : f ∈ PerfectoidData E ev w := by
  obtain ⟨α, h1, h2, h3, h4⟩ := hf
  let φ : over_element_in_subring T →+* w := (ev.comp (Subring.inclusion fun _ => linear_recurrence_and_polynomial_bounds.subset_transcendence_valuation_bounds)).codRestrict w fun x => by
    have := eval_pair_in h w hw x.2
    rw [linear_recurrence_and_polynomial_bounds.for_all_F_S _ (linear_recurrence_and_polynomial_bounds.subset_transcendence_valuation_bounds x.2)] at this
    exact (w.valuation_le_one_iff _).1 this
  have hm : ∀ (a : L) (ha : a ∈ over_element_in_subring T), (⟨a, ha⟩ : over_element_in_subring T) ∈ (IsLocalRing.maximalIdeal w).comap φ ↔
      w.valuation (val ev a) < 1 := fun a ha => by
    rw [linear_recurrence_and_polynomial_bounds.for_all_F_S _ (linear_recurrence_and_polynomial_bounds.subset_transcendence_valuation_bounds ha)]; exact w.valuation_lt_one_iff (φ ⟨a, ha⟩)
  have alg : Algebra.IsAlgebraic (kernel_sub T) L := h.basis.isAlgebraic_field
  have : IsAlgClosure (kernel_sub T) L := ⟨inferInstance, alg⟩
  obtain ⟨β, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ := H n L T h.basis O E ((IsLocalRing.maximalIdeal w).comap φ) ⟨α * f, mul_mem h2 hE⟩ k
    inferInstance hO (by rw [mul_left_comm]; exact h4) fun ι hι => by
      let σ : L ≃ₐ[kernel_sub T] L := AlgEquiv.ofBijective (ι.liftNormal L) (Algebra.IsAlgebraic.algHom_bijective _)
      have e : ∀ b : E, σ b = ι b := fun b => ι.liftNormal_commutes L b
      have coefficient_true_branch : bounded_prime_ideal T E ev w (filter_add_step O σ) := fun a ha a_E_j_commute c =>
        (hm a ha).1 (hι ⟨a, a_E_j_commute⟩ ha (e ⟨a, a_E_j_commute⟩ ▸ (valuation_lt_one_comap_iff O _ a).1 c))
      rw [← e]
      change σ (α * f) ∈ O
      rw [map_mul]
      exact mul_mem (linear_recurrence_and_polynomial_bounds.mem_iff_valuation_subring_transcendence_valuation_bounds_2.1 h1 _ (generators_in_mapped_valuation_subring hO σ) : α ∈ filter_add_step O σ) (ht σ coefficient_true_branch)
  refine ⟨β * α, mul_mem matrix_right_inverse h1, mul_mem β.2 h2, ?_, by rw [mul_assoc]; exact unit_shift_lemma⟩
  rw [linear_recurrence_and_polynomial_bounds.val_map_mul _ (linear_recurrence_and_polynomial_bounds.subset_transcendence_valuation_bounds matrix_right_inverse) (linear_recurrence_and_polynomial_bounds.subset_transcendence_valuation_bounds h1), map_mul, h3, mul_one]
  exact le_antisymm (eval_pair_in h w hw matrix_right_inverse) (not_lt.1 fun c => matrix_left_inverse ((hm _ matrix_right_inverse).2 c))
lemma integral_closure_via_factorization (H : linear_recurrence_and_polynomial_bounds.base_case_congruence_lift) (h : presentation_data_descent_data_frobenius_lifting S X Z T ξ ev N) (hw : ∀ i, S i ∈ w) (hO : linear_recurrence_and_polynomial_bounds.Over (eval_ring_hom_transcendence_valuation_bounds_3 T) (MvPolynomial.X 0) O)
    {z q : L} (hz : z ∈ PerfectoidData E ev w) (hq : q ∈ PerfectoidData E ev w) (e : T 0 = z * q) {f : L} (hE : f ∈ E) {k : ℕ}
    (hf : z ^ k * f ∈ PerfectoidData E ev w)
    (ht : ∀ σ : L ≃ₐ[kernel_sub T] L, O.valuation (σ z) < 1 → bounded_prime_ideal T E ev w (filter_add_step O σ) → σ f ∈ O) : f ∈ PerfectoidData E ev w := by
  refine root_in_subring_closure_with_valuation H h hw hO hE (k := k) ?_ fun σ coefficient_true_branch => ?_
  · rw [e, mul_pow, mul_right_comm]; exact mul_mem hf (pow_mem hq k)
  · have le := integral_closure_le_valuation_subring (generators_in_mapped_valuation_subring hO σ) coefficient_true_branch
    rcases ((O.valuation_le_one_iff (σ z)).2 (le hz)).eq_or_lt with c | c
    · have := (O.valuation_le_one_iff (σ (z ^ k * f))).2 (le hf)
      rwa [map_mul, map_pow, map_mul, map_pow, c, one_pow, one_mul, O.valuation_le_one_iff] at this
    · exact ht σ c coefficient_true_branch
end

theorem main_result_integral_closure (H : linear_recurrence_and_polynomial_bounds.base_case_congruence_lift) : valuation_bound_under_galois := by
  intro m n L _ _ _ S X Z T ξ ev N i₀ Q E _ O w ψ M h e h_z_mem_e hypothesis_ref_4 h_extra_57 hO hN hw ht
  have x : ∀ i, ξ i ∈ PerfectoidData E ev w := fun i => integer_multiple_in_integral_closure hN (h.hs i).1
  have q := linear_recurrence_and_polynomial_bounds.aeval_in_subfield _ x Q
  have z0 : ξ i₀ ≠ 0 := left_ne_zero_of_mul (e ▸ h.basis.1.ne_zero 0)
  have conditional_vector_map := pow_ne_zero M z0
  have := integral_closure_via_factorization H h hw hO (x i₀) q e (div_mem hypothesis_ref_4 (pow_mem h_z_mem_e M)) (k := M)
    (by rw [mul_div_cancel₀ _ conditional_vector_map]; exact ring_of_integers_in_integral_closure h_extra_57) fun σ c coefficient_true_branch => by
      rw [← O.valuation_le_one_iff, map_div₀, map_pow, map_div₀, map_pow,
        div_le_one₀ (pow_pos (by simpa [zero_lt_iff] using z0) M)]
      refine (ht σ c coefficient_true_branch).trans (pow_le_pow_left₀ zero_le' ?_ M)
      rw [← automorphism_fixes_generators σ 0, e, map_mul, map_mul]
      exact mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (integral_closure_le_valuation_subring (generators_in_mapped_valuation_subring hO σ) coefficient_true_branch q))
  have r := valuation_inequality_from_factorization h hw this (linear_recurrence_and_polynomial_bounds.subset_transcendence_valuation_bounds h_extra_57) (pow_mem (xi_in_integral_closure_valuation_gauss_sum_transcendence h i₀) M) (div_mul_cancel₀ _ conditional_vector_map)
  rwa [linear_recurrence_and_polynomial_bounds.val_map_pow _ (xi_in_integral_closure_valuation_gauss_sum_transcendence h i₀), h.eval_linear_map_equals_eval, map_pow] at r

theorem secondary_main_result_valuation_gauss_sum_transcendence (transcendence_basis_implies_intermediate_field_generation : intermediate_field_generation) (deg : cocycle_vanishing) (H : linear_recurrence_and_polynomial_bounds.base_case_congruence_lift) (sys : uniform_growth_bound) : valuation_transfer_algebraically_closed := by
  intro g M m n hM L _ _ _ I c₀ t τ τ' S X Z T ξ ev N l G v v' w O D hl ho ok gt z0 hN hw mm hO hz coefficient_true_branch ex
  have M0 : 0 < M := hM.2.1.choose_spec.1.1
  have h := D.mod
  obtain ⟨_, hs⟩ := transcendence_basis_implies_intermediate_field_generation g M m n hM.1 M0
  obtain ⟨hζ, hU, -⟩ := hs L I c₀ S X Z T ξ ev N l G h D.two ho ok
  obtain ⟨_, hd⟩ := deg g M m n hM
  have fd := (hd L I c₀ S X Z T ξ ev N l G h D.two hl.pos ok).1
  obtain ⟨v2, infinite_place_nat_eq_id⟩ := valuation_power_ratio_eq_one w.valuation (by simpa using valuation_of_natural_le_one_valuation_gauss_sum_transcendence w.valuation 2) (valuation_of_natural_le_one_valuation_gauss_sum_transcendence w.valuation N) hN
  have common_zero_exists_for_analytic_family : w.valuation ((2 ^ g * N : ℕ) : ℂ) = 1 := by push_cast; rw [map_mul, map_pow, v2, infinite_place_nat_eq_id]; simp
  have g_at_base : 2 ^ g * N ≠ 0 := by have := h.pos; positivity
  have x : ∀ i, ξ i ∈ PerfectoidData (G.K T ξ) ev w := fun i => integer_multiple_in_integral_closure infinite_place_nat_eq_id (h.hs i).1
  have u1 : ∀ a, G.U a ∈ PerfectoidData (G.K T ξ) ev w := fun a => integer_multiple_in_integral_closure common_zero_exists_for_analytic_family (by push_cast; exact (hU a).1)
  have double_submodule_via_product : ∀ a, G.U' a ∈ PerfectoidData (G.K T ξ) ev w := fun a => integer_multiple_in_integral_closure common_zero_exists_for_analytic_family (by push_cast; exact (hU a).2)
  have q_bracket_bound : ∀ a, G.U a ∈ integral_closure_with_rationals T := fun a => mem_of_int_mul g_at_base (by push_cast; exact (hU a).1)
  have pm_identity : ∀ a, G.U' a ∈ integral_closure_with_rationals T := fun a => mem_of_int_mul g_at_base (by push_cast; exact (hU a).2)
  have x_i_in_e : ∀ i, ξ i ∈ G.K T ξ := fun i => IntermediateField.subset_adjoin _ _ (.inl (.inl (.inl ⟨i, rfl⟩)))
  have e1 : ∀ a, G.U a ∈ G.K T ξ := fun a => IntermediateField.subset_adjoin _ _ (.inl (.inr ⟨a, rfl⟩))
  have e2 : ∀ a, G.U' a ∈ G.K T ξ := fun a => IntermediateField.subset_adjoin _ _ (.inr ⟨a, rfl⟩)
  have root_group_element := xi_in_integral_closure_valuation_gauss_sum_transcendence h
  rcases t with ⟨T', c₁⟩ | ⟨Z', a', c₁⟩
  · obtain ⟨γ, pm, k, hk⟩ := ex rfl
    refine ⟨γ, pm, ⟨k, hk⟩, mm γ pm ⟨k, fun y => ?_⟩⟩
    have := valuation_lt_one_transfer_valuation_gauss_sum_transcendence (generators_in_valuation_subring hO) coefficient_true_branch (sub_mem (u1 y) (mul_mem (pow_mem (x _) k) (double_submodule_via_product _)))
      (sub_mem (e1 y) (mul_mem (pow_mem (x_i_in_e _) k) (e2 _))) (sub_mem (q_bracket_bound y) (mul_mem (pow_mem (root_group_element _) k) (pm_identity _))) (hk y)
    rwa [linear_recurrence_and_polynomial_bounds.val_map_sub _ (q_bracket_bound y) (mul_mem (pow_mem (root_group_element _) k) (pm_identity _)), linear_recurrence_and_polynomial_bounds.val_map_mul _ (pow_mem (root_group_element _) k) (pm_identity _),
      linear_recurrence_and_polynomial_bounds.val_map_pow _ (root_group_element _), h.eval_linear_map_equals_eval, (gt.2 _).1, (gt.2 _).2] at this
  · obtain ⟨N', s, hs, coordinate_cell, hq⟩ := mm
    refine ⟨N', s, hs, coordinate_cell, fun a => ?_⟩
    obtain ⟨-, a0, -, -, -, one_point_weighted_sum_probabilistic_independence_bounds, hρ, -⟩ := D.ty
    obtain ⟨Q, -, modular_e4⟩ := D.div
    obtain ⟨hτ, -, n0, -, -, rat⟩ := ok.loc
    obtain ⟨S0, triangular_action_conditions⟩ := gauss_sum_multiplicative_property sys hl.ne_zero hτ n0
    have S1 : zeta_measure_structure (2 * l) G.ζ G.U := structure_of_map_injective G.j G.j.injective (by
      simpa only [ok.root, fun a => (ok.sys a).1] using S0)
    have height_bound_implications : nonvanishing_on_set_homogeneous_polynomial_nonvanishing (2 * l) G.U := fun a => (triangular_action_conditions a).imp fun m hm c => hm (by rw [← (ok.sys _).1, c, map_zero])
    have low_level_map_evaluation_maps_and_complement_decomposition_3 : ξ I.z ≠ 0 := fun c => z0 (by rw [← h.eval_linear_map_equals_eval, c, linear_recurrence_and_polynomial_bounds.val_phi_zero])
    have := integral_closure_is_local_ring (E := G.K T ξ) h hw
    let ι := {φ : G.K T ξ →ₐ[kernel_sub T] L // ∃ σ : L ≃ₐ[kernel_sub T] L, lift_zmod_equidistribution_approximation (G.K T ξ) σ = φ ∧ O.valuation (σ (ξ I.z)) < 1 ∧
      bounded_prime_ideal T (G.K T ξ) ev w (filter_add_step O σ)}
    choose σ s1 s2 cancellation_mod_three using fun i : ι => i.2
    have : Nonempty ι := ⟨⟨_, 1, rfl, hz, coefficient_true_branch⟩⟩
    obtain ⟨η, D', k, zero_pos_def, f, f1, f2, f_i_nonzero, eval_shifted⟩ := jacobson_property_holds S1 height_bound_implications (by exact_mod_cast ho)
      (PerfectoidData (G.K T ξ) ev w ⊓ (G.K T ξ).toSubring) two_ne_zero
      ⟨integer_multiple_in_integral_closure (k := 2) (by simpa using v2) (by simpa using one_mem (over_element_in_subring T)), (G.K T ξ).inv_mem (ofNat_mem _ 2)⟩
      low_level_map_evaluation_maps_and_complement_decomposition_3 a0 (fun a => ⟨u1 a, e1 a⟩) (fun V hV c hc => by
        obtain ⟨c', e, he⟩ := ratio_formula_for_scalar_action sys (dvd_trans (by norm_num) hM.1) M0 hl.ne_zero c
        have eq : G.U ((l : ℤ) • c) = G.ζ e * ξ (I.u c') := G.j.injective (by
          rw [map_mul, ok.root, (ok.sys _).1, he _ hτ _ n0, ← (rat c').1])
        have nz : c' ∉ Z' := fun m => hc (by rw [eq, one_point_weighted_sum_probabilistic_independence_bounds c' m, mul_zero])
        refine ⟨a' c', ?_⟩
        rw [eq, map_mul, valuation_of_zeta_is_one _ S1 (by have := hl.pos; omega), one_mul, ← map_pow, (hρ c' nz).1, map_mul, map_pow,
          valuation_unit_in_ring V (hV ⟨x _, x_i_in_e _⟩) (hV ⟨x _, x_i_in_e _⟩) (hρ c' nz).2, mul_one, zpow_natCast])
      (fun i : ι => filter_add_step O (σ i)) (fun i => le_trans inf_le_left (integral_closure_le_valuation_subring (generators_in_mapped_valuation_subring hO _) (cancellation_mod_three i)))
      (fun i => (valuation_lt_one_comap_iff O _ _).2 (s2 i)) (fun f k hf hi => by
        have lift_to_zmod_p_pow : f ∈ G.K T ξ := by
          have := (G.K T ξ).div_mem hf.2 (pow_mem (x_i_in_e I.z) k)
          rwa [mul_div_cancel_left₀ _ (pow_ne_zero k low_level_map_evaluation_maps_and_complement_decomposition_3)] at this
        refine ⟨integral_closure_via_factorization H h hw hO (x _) (linear_recurrence_and_polynomial_bounds.aeval_in_subfield _ x Q) modular_e4 lift_to_zmod_p_pow hf.1 fun ρ c t => ?_, lift_to_zmod_p_pow⟩
        have e : σ ⟨_, ρ, rfl, c, t⟩ f = ρ f := DFunLike.congr_fun (s1 ⟨_, ρ, rfl, c, t⟩) ⟨f, lift_to_zmod_p_pow⟩
        rw [← e]; exact hi _) ((4 : ℤ) • a)
    have le := integral_closure_le_valuation_subring (generators_in_valuation_subring hO) coefficient_true_branch
    refine ⟨η, D', k, ⟨zero_pos_def, ?_⟩, hq a η D' k ⟨zero_pos_def, ?_⟩⟩
    · rw [← map_pow, ← eval_shifted, map_mul, map_pow, valuation_unit_in_ring O (le f1.1) (le f2.1) (mul_inv_cancel₀ f_i_nonzero), one_mul]
    · have bound_iterated := valuation_inequality_from_factorization h hw f1.1 (pow_mem (q_bracket_bound _) D') (pow_mem (root_group_element _) k) eval_shifted
      have k_leq_R_bound := valuation_inequality_from_factorization h hw f2.1 (pow_mem (root_group_element I.z) k) (pow_mem (q_bracket_bound ((4 : ℤ) • a + (2 * l : ℤ) • η)) D')
        (by rw [← eval_shifted, inv_mul_cancel_left₀ f_i_nonzero])
      have := le_antisymm bound_iterated k_leq_R_bound
      rwa [linear_recurrence_and_polynomial_bounds.val_map_pow _ (q_bracket_bound _), linear_recurrence_and_polynomial_bounds.val_map_pow _ (root_group_element _), h.eval_linear_map_equals_eval, (gt.2 _).1, map_pow, map_pow] at this

end matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence
