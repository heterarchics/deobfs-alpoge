import Proofs.toroidal_closure_pairing
import Proofs.engel_subalgebra_valuation

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.zmod_two
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2 algebraic_group_decomposition
open frobenius_lift_framework (graded_structure)

variable {n l : ℕ} {H : graded_structure n l} (σ : Std H)
include σ
theorem iterate_f_bound {w : sq_matrix n ℂ} (hm : parabolic_automorphism_structure H.L w) {y y' d} (e : w *ᵥ y = y') (c : y ∈ vanishing_submodule_algebraic_group_decomposition H ℂ {0}) (a : ad H.L ℂ y' = diagonal d)
    (r : ∀ i, H.wt i ≠ 0 → d i ≠ 0) : w ∈ peirce_condition H ℂ {0} := fun z p i q => by
  obtain ⟨t, ht⟩ := σ.admissible_decomposition c
  have := congrFun (hm.commutator_x y z) i
  rw [e, a, mulVec_diagonal, show ad H.L ℂ y *ᵥ z = 0 from funext fun j => by
    rw [ht, digit_weighted_with_piecewise_gamma, mulVec_diagonal]
    exact mul_eq_zero.2 ((eq_or_ne (H.wt j) 0).imp (fun s => by simp [s, dotProduct]) (p j)), mulVec_zero] at this
  exact (mul_eq_zero.1 this.symm).resolve_left (r i q)
theorem factorial_invertible_in_subring_bounded (c : ℕ) (k : Type) [Field k] [CharZero k] : base_change_data c (⊤ : Subring k) :=
  ⟨_, trivial, inv_mul_cancel₀ (Nat.cast_ne_zero.2 c.factorial_ne_zero)⟩
open Classical in
theorem semisimple_ad_reach_zero (at_5 : algebraic_group_decomposition.separable_element) {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {x : vec_2 n k} (s : bounded_sum_inductive (D_action_on_c_via_phi H.L.c k x)) :
    ∃ r ∈ G H ⊤ (⊤ : Subring k), ∃ r' ∈ G H ⊤ (⊤ : Subring k), r * r' = 1 ∧ r *ᵥ x ∈ vanishing_submodule_algebraic_group_decomposition H k {0} ∧ ∃ t, ad H.L k (r *ᵥ x) = digit_weighted_with_piecewise_gamma H t ∧
      l ≤ (D_action_on_c_via_phi H.L.c k x).charpoly.natTrailingDegree ∧ ((D_action_on_c_via_phi H.L.c k x).charpoly.natTrailingDegree ≤ l →
        ∀ i, H.wt i ≠ 0 → (fun j => (H.wt i j : k)) ⬝ᵥ t ≠ 0) := by
  obtain ⟨c, -, hc⟩ := at_5 n l H σ
  have γ := (parameterized_level_map σ k).1
  obtain ⟨r, r1, r2⟩ := (hc ⊤ k (factorial_invertible_in_subring_bounded σ c k)).2.1 x s
  rw [K_equals_G_when_two_is_unit γ.two] at r1
  obtain ⟨r', minimum_exponential_sum_implies_zero_derivative, fin24_to_fin4_integer_table, etale_lifting_2⟩ := γ.G_has_inverses r1
  obtain ⟨t, ht⟩ := σ.admissible_decomposition r2
  have q := charpoly_trailing_degree_diagonal_conjugacy (A := D_action_on_c_via_phi H.L.c k x) etale_lifting_2 (show ad H.L k x * r' = r' * digit_weighted_with_piecewise_gamma H t by
    rw [← ht, parabolic_automorphism_structure.ad_linear_expansion (γ.G_is_in_domain r1).2 fin24_to_fin4_integer_table, ← mul_assoc, ← mul_assoc, etale_lifting_2, one_mul])
  have u : (Finset.univ.filter fun i => H.wt i = 0) ⊆ Finset.univ.filter fun i => (fun j => (H.wt i j : k)) ⬝ᵥ t = 0 :=
    Finset.monotone_filter_right _ fun i _ p => by simp [p, dotProduct]
  rw [q]
  exact ⟨r, r1, r', minimum_exponential_sum_implies_zero_derivative, fin24_to_fin4_integer_table, r2, t, ht, σ.rank.ge.trans (Finset.card_le_card u), fun p i a b => a (Finset.mem_filter.1
    ((Finset.eq_of_subset_of_card_le u (p.trans σ.rank.ge)).ge (Finset.mem_filter.2 ⟨Finset.mem_univ i, b⟩))).2⟩
theorem index_type_constructor (at_5 : algebraic_group_decomposition.separable_element) (F : Subfield ℂ) (g : sq_matrix n F) (hg : g.map (algebraMap F ℂ) ∈ G H ⊤ (⊤ : Subring ℂ)) {P P' d} (e : P * P' = 1)
    (f : g.map (algebraMap F ℂ) * P = P * diagonal d) : ∃ ϱ ∈ G H ⊤ (⊤ : Subring ℂ), (∀ i j, IsAlgebraic F (ϱ i j)) ∧
      (∀ τ : ℂ ≃+* ℂ, (∀ a : F, τ a = a) → ϱ⁻¹ * ϱ.map τ ∈ N H ⊤ ⊤) ∧
      ∀ b ∈ G H ⊤ (⊤ : Subring ℂ), (∀ v, g.map (algebraMap F ℂ) *ᵥ v = v → b *ᵥ v = v) → ϱ⁻¹ * b * ϱ ∈ T H ⊤ := by
  classical
  obtain ⟨c, -, hc⟩ := at_5 n l H σ
  obtain ⟨γ, -, μ⟩ := parameterized_level_map σ ℂ
  obtain ⟨s, s1, t, t1, u, u1, s2, unit_l_adic_element⟩ := (hc ⊤ ℂ (factorial_invertible_in_subring_bounded σ c ℂ)).1 _ hg
  obtain ⟨s', cancellation_mod_three, -, existence_bound_nat_param⟩ := γ.G_has_inverses s1
  obtain ⟨y₁, d₁, one_le_y_x, y2, h_zero_set_cover, -⟩ := γ.at_4
  obtain ⟨w, -, rfl⟩ := differential_order.mem_torus_iff_diagonal.1 t1
  have v1 := nilpotent_conjugation_fixed_vector e f existence_bound_nat_param s2 unit_l_adic_element (element_in_set_is_nilpotent (ρ := 1) (weight_support_monotone ((differential_order.graded_piece_characterization γ.tohypothesis_structure_nonzero_weights).1 u1).2 fun v p => p.2)) (v := y₁) (funext fun i => by
    rw [differential_order.diagonal_torus_element_root_group_frobenius, mulVec_diagonal]
    exact (eq_or_ne (H.wt i) 0).elim (fun p => by simp [p, differential_order.prod_pow_units_at_zero_equals_one]) fun p => by rw [y2 i p, mul_zero])
  obtain ⟨y, def_delta_weighted_term, h_self_of_nhds_2⟩ := integrand (c := H.L.c) (g - 1) (v := s' *ᵥ y₁) (by rwa [map_subtracts_identity, eigenvalue_condition_iff])
  rw [charpoly_trailing_degree_diagonal_conjugacy (A := D_action_on_c_via_phi H.L.c ℂ _) (d := d₁) existence_bound_nat_param (one_le_y_x ▸ ((γ.G_is_in_domain cancellation_mod_three).2 y₁).symm :)] at h_self_of_nhds_2
  replace h_self_of_nhds_2 := h_self_of_nhds_2.trans ((Finset.card_le_card (Finset.monotone_filter_right _ fun i _ p => by_contra fun q =>
    (h_zero_set_cover i q).ne_zero p)).trans σ.rank.le)
  let k := algebraicClosure F ℂ
  have : IsAlgClosed k := (algebraicClosure.isAlgClosure F ℂ).isAlgClosed
  rw [← charpoly_trailing_degree_ring_hom_invariant (algebraMap F k), map_ad_map] at h_self_of_nhds_2
  obtain ⟨r, r1, r', r2, minimum_exponential_sum_implies_zero_derivative, fin24_to_fin4_integer_table, t, etale_lifting_2, -, invariant_poly_extension⟩ := semisimple_ad_reach_zero σ at_5 ((low_map_injective σ.transpose_relation).at_4 fun x p =>
    let ⟨_, _, _, _, _, _, _, _, q, _⟩ := semisimple_ad_reach_zero σ at_5 p; h_self_of_nhds_2.trans q)
  let ψ := algebraMap k ℂ
  have two := (parameterized_level_map σ k).1.two
  replace r1 : r.map ψ ∈ _ := map_matrix_preserves_group ψ two r1
  replace r2 : r'.map ψ ∈ _ := map_matrix_preserves_group ψ two r2
  have al : ∀ i j, IsAlgebraic F (r'.map ψ i j) := fun i j => mem_algebraicClosure_iff.1 (r' i j).2
  replace minimum_exponential_sum_implies_zero_derivative : r.map ψ * r'.map ψ = 1 := by rw [← Matrix.map_mul, minimum_exponential_sum_implies_zero_derivative]; simp
  have z : ψ ∘ (r *ᵥ algebraMap F k ∘ y) = r.map ψ *ᵥ algebraMap F ℂ ∘ y := map_matrix_mul_vec_commute ψ _ _
  replace fin24_to_fin4_integer_table : r.map ψ *ᵥ algebraMap F ℂ ∘ y ∈ vanishing_submodule_algebraic_group_decomposition H ℂ {0} := z ▸ fun i p => (congrArg ψ (fin24_to_fin4_integer_table i p)).trans ψ.map_zero
  let χ : (Fin l → ℤ) →+ ℂ := .mk' (fun v => ψ ((fun j => (v j : k)) ⬝ᵥ t)) fun a b => by
    simp only [Pi.add_apply, Int.cast_add, dotProduct, add_mul, Finset.sum_add_distrib, map_add]
  replace etale_lifting_2 : ad H.L ℂ (r.map ψ *ᵥ algebraMap F ℂ ∘ y) = diagonal fun i => χ (H.wt i) :=
    z ▸ (map_ad_map (c := H.L.c) ψ _).symm.trans ((congrArg (Matrix.map · ψ) etale_lifting_2).trans (diagonal_map ψ.map_zero))
  replace invariant_poly_extension : ∀ i, H.wt i ≠ 0 → χ (H.wt i) ≠ 0 := fun i p => (map_ne_zero ψ).2 (invariant_poly_extension h_self_of_nhds_2 i p)
  replace def_delta_weighted_term := (bounded_of_succ (algebraMap F ℂ)).2 def_delta_weighted_term
  rw [map_subtracts_identity, eigenvalue_condition_iff] at def_delta_weighted_term
  have construct_M_F : ∀ τ : ℂ ≃+* ℂ, (∀ a : F, τ a = a) → τ.toRingHom ∘ algebraMap F ℂ ∘ y = algebraMap F ℂ ∘ y := fun τ p => funext fun i => p _
  clear z h_self_of_nhds_2
  generalize algebraMap F ℂ ∘ y = Y, r.map ψ = R, r'.map ψ = ϱ at *
  have valuation_growth_bound : ϱ *ᵥ R *ᵥ Y = Y := by rw [mulVec_mulVec, mul_eq_one_comm.1 minimum_exponential_sum_implies_zero_derivative, one_mulVec]
  refine ⟨ϱ, r2, al, fun τ p => ?_, fun b p q => ?_⟩ <;> rw [inv_eq_left_inv minimum_exponential_sum_implies_zero_derivative]
  · have m : R * ϱ.map τ.toRingHom ∈ _ := mul_mem r1 (map_matrix_preserves_group τ.toRingHom γ.two r2)
    have m' : R.map τ.toRingHom * ϱ ∈ _ := mul_mem (map_matrix_preserves_group τ.toRingHom γ.two r1) r2
    obtain ⟨ω, hω⟩ := γ.monomial_two_var μ (γ.G_is_in_domain m).2 (g' := R.map τ.toRingHom * ϱ)
      (differential_order.product_of_inverses minimum_exponential_sum_implies_zero_derivative (by rw [← Matrix.map_mul, mul_eq_one_comm.1 minimum_exponential_sum_implies_zero_derivative]; simp))
      (iterate_f_bound σ (γ.G_is_in_domain m).2 (y := τ.toRingHom ∘ (R *ᵥ Y)) (by rw [← mulVec_mulVec, ← map_matrix_mul_vec_commute, valuation_growth_bound, construct_M_F τ p])
        (fun i q => (congrArg τ (fin24_to_fin4_integer_table i q)).trans τ.map_zero) etale_lifting_2 invariant_poly_extension)
      (iterate_f_bound σ (γ.G_is_in_domain m').2 (y' := τ.toRingHom ∘ (R *ᵥ Y)) (by rw [← mulVec_mulVec, valuation_growth_bound, map_matrix_mul_vec_commute, construct_M_F τ p]) fin24_to_fin4_integer_table
        ((map_ad_map (c := H.L.c) _ _).symm.trans ((congrArg (Matrix.map · τ.toRingHom) etale_lifting_2).trans (diagonal_map τ.toRingHom.map_zero)))
        fun i q => (map_ne_zero τ.toRingHom).2 (invariant_poly_extension i q))
    exact ⟨m, fun j q => (hω.ex γ.tohypothesis_structure_nonzero_weights m j).imp fun i s => hω.vec_single_of_vanishing q s.1⟩
  · have m := mul_mem (mul_mem r1 p) r2
    refine weight_condition_implies_T_membership σ χ (fun i s m m0 => smul_ne_zero m0.ne' (invariant_poly_extension i s)) m fun a a' s => mul_left_cancel₀ s ?_
    have := congrFun₂ ((γ.G_is_in_domain m).2 (R *ᵥ Y)) a a'
    rw [← mulVec_mulVec, ← mulVec_mulVec, valuation_growth_bound, q Y def_delta_weighted_term, etale_lifting_2, mul_diagonal, diagonal_mul] at this
    exact (mul_comm _ _).trans this.symm
theorem simultaneous_conjugation_of_commuting_algebraic_elements (at_5 : algebraic_group_decomposition.separable_element) (F : Subfield ℂ) {κ : Type} [Fintype κ] (j : Option κ → sq_matrix n ℂ)
    (m : ∀ a, j a ∈ G H ⊤ ⊤ ⊓ MonoidHom.mrange (algebraMap F ℂ).mapMatrix) (cm : ∀ a b, j a * j b = j b * j a) (s : ∀ a, bounded_sum_inductive (j a))
    {p : ℕ} (v : frobenius_lift_framework.rule_entry p) (hp : n + 1 < p) (fiber_norm_scaling : ∀ a i i', v.ν (((j (some a) - 1) ^ n) i i') ≤ (p : ℝ)⁻¹) :
    ∃ ϱ ∈ G H ⊤ (⊤ : Subring ℂ), (∀ i j, IsAlgebraic F (ϱ i j)) ∧
      (∀ τ : ℂ ≃+* ℂ, (∀ a : F, τ a = a) → ϱ⁻¹ * ϱ.map τ ∈ N H ⊤ ⊤) ∧ ∀ a, ϱ⁻¹ * j a * ϱ ∈ T H ⊤ := by
  obtain ⟨P, P', d, u, f⟩ := simultaneous_diagonalization_semisimple j cm s
  obtain ⟨_, ⟨g1, g, rfl⟩, γ, g2, eta2_over_eta3_cubed⟩ := convex_combination_probabilistic_independence_bounds_3 _ (m none) (f none) (fun a => j (some a)) (fun a => d (some a)) Finset.univ fun a _ =>
    ⟨m _, f _, fun i _ => root_of_unity_triviality v.le_add_dup v.hp.1 v.hp.2 hp (eigenvalue_norm_le_one v.le_add_dup u (power_of_diagonalized_matrix (shift_diagonalized_matrix (f _)) n) (fiber_norm_scaling a) i)⟩
  obtain ⟨ϱ, r1, r2, minimum_exponential_sum_implies_zero_derivative, fin24_to_fin4_integer_table⟩ := index_type_constructor σ at_5 F g g1 u g2
  refine ⟨ϱ, r1, r2, minimum_exponential_sum_implies_zero_derivative, fun a => fin24_to_fin4_integer_table _ (m a).1 fun v t => eigenvalue_condition_iff.1 (kernel_inclusion_via_zero_pattern u (shift_diagonalized_matrix g2) (shift_diagonalized_matrix (f a))
    (fun i s => sub_eq_zero.2 ?_) (eigenvalue_condition_iff.2 t))⟩
  cases a
  exacts [(eta2_over_eta3_cubed i (sub_eq_zero.1 s)).1, (eta2_over_eta3_cubed i (sub_eq_zero.1 s)).2 _ (Finset.mem_univ _)]
omit σ
theorem p_adic_norm_bound {p : ℕ} (e : Loc p) (w : discrete_valuation_ring_with_uniformizer e.W e.ϖ) (a : e.K) (q : e.v.ν a < 1) : e.v.ν a ≤ (p : ℝ)⁻¹ := by
  obtain ⟨-, w_is_grade_zero, w_of_EE_identity⟩ := w
  have m : ∀ a : e.K, a ∈ e.W ↔ e.v.ν a ≤ 1 := fun a => e.valuation_power_set_bound a
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.1 (w_of_EE_identity.le ((IsLocalRing.mem_maximalIdeal ⟨a, (m a).2 q.le⟩).2 fun z => by
    obtain ⟨u, hu⟩ := z.exists_left_inv
    have : u.1.1 * a.1 = 1 := congrArg (fun x : e.W => x.1.1) hu
    have := congrArg e.v.ν this
    rw [map_mul, map_one] at this
    exact this.not_lt (mul_lt_one_of_nonneg_of_lt_one_right ((m _).1 u.2) (e.v.ν.nonneg _) q)))
  rw [← show u.1.1 * e.ϖ.1.1 = a.1 from congrArg (fun x : e.W => x.1.1) hu, map_mul, e.hϖ, ← e.v.hp.2]
  exact mul_le_of_le_one_left (e.v.ν.nonneg _) ((m _).1 u.2)
theorem tor (at_5 : algebraic_group_decomposition.separable_element) (leaf_2 : loc_global_hypotheses) : existence_x := fun s => ⟨s.s.N + 1, Nat.succ_pos _, fun p e he hp b S hb block_extract_lower_right fb hS => by
  subst he
  have σ := e.hH.1
  obtain ⟨w_of_EE_identity, -, -, -, -, -, -, w_of_WEx_identity⟩ := leaf_2.2 p e
  have eqv_scaling : G e.H ⊤ e.W.toSubring ≤ G e.H ⊤ ⊤ :=
    sup_le (t_upper_bound fun ν u _ _ => torus_in_group_G (unit_action_in_T ν trivial trivial)) (upper_monotone_in_level fun i a b _ _ => root_elem_in_group_G a b trivial)
  let j : Option S → sq_matrix e.s.N e.K := fun a => a.elim b Subtype.val
  have hj : ∀ a, j a ∈ G e.H ⊤ ⊤ ∧ filtration_structure_module_map_teichmuller_2.separable_element (j a) ∧ (j a).map e.σ = j a := by
    rintro (_ | ⟨a, m⟩)
    exacts [⟨hb, block_extract_lower_right, fb⟩, ⟨eqv_scaling (hS a m).1, (hS a m).2.1, (hS a m).2.2.1⟩]
  have cm : ∀ a a', j a * j a' = j a' * j a := by
    rintro (_ | ⟨a, m⟩) (_ | ⟨a', m'⟩)
    exacts [rfl, (hS a' m').2.2.2.1.symm, (hS a m).2.2.2.1, (hS a m).2.2.2.2.1 a' m']
  obtain ⟨ϱ, r1, r2, minimum_exponential_sum_implies_zero_derivative, fin24_to_fin4_integer_table⟩ := simultaneous_conjugation_of_commuting_algebraic_elements σ at_5 (e.K ⊓ RingHom.eqLocusField e.v.σ.toRingHom (RingHom.id ℂ)) (fun a => (j a).map e.K.subtype)
    (fun a => ⟨map_matrix_preserves_group e.K.subtype two_ne_zero.isUnit (hj a).1, of fun i i' => ⟨j a i i', (j a i i').2,
      (e.hK.1 _).symm.trans (congrArg Subtype.val (congrFun₂ (hj a).2.2 i i'))⟩, Matrix.ext fun _ _ => rfl⟩)
    (fun a a' => by rw [← Matrix.map_mul, cm, Matrix.map_mul]) (fun a => separable_minpoly_implies_semisimple _ (hj a).2.1) e.v hp fun a i i' => by
      rw [← map_subtracts_identity, ← Matrix.map_pow]; exact p_adic_norm_bound e w_of_EE_identity _ ((hS _ a.2).2.2.2.2.2 i i')
  refine ⟨ϱ, ⟨r1, r2, fun τ t => minimum_exponential_sum_implies_zero_derivative τ fun a => sub_eq_zero.1 (e.v.ν.nonpos_iff.1 (le_of_forall_pos_le_add fun ε ε0 => ?_))⟩,
    ⟨fb, fin24_to_fin4_integer_table none⟩, fun a m => ⟨(hS a m).2.2.1, fin24_to_fin4_integer_table (some ⟨a, m⟩)⟩⟩
  obtain ⟨x, hx⟩ := (w_of_WEx_identity ⟨a.1, a.2.1⟩).1 (Subtype.ext ((e.hK.1 _).trans a.2.2)) ε ε0
  rw [show τ a - a = τ (a - x) - (a - x) by simp, zero_add]
  exact (ramsey_countable_set_all e.v.le_add_dup ε0.le).sub_mem ((t _).trans_le hx.le) hx.le⟩

end almost_complex_lattice_automorphic.zmod_two
