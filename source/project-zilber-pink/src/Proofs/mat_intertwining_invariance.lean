import Proofs.scaled_homomorphism_action

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.measurable_bounded_measurable_bounded_integrability
open almost_complex_lattice_automorphic.transfer_structure_congruence hiding k
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4 almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift.main_structure_graded_algebra_evaluation_complex almost_complex_lattice_automorphic.cell_lifting_data.T
open almost_complex_lattice_automorphic.matrix_degree_bounded (multiplier_structure transpose_2 admissible_moduli transcendental_witness has_good_index matrix_inverse_data)
variable {T : structure_equiv_lift} {D D' : data_bundle_almost_complex_lattice_automorphic} {o : arithmetic_data_structure_arithmetic_galois_representation_data T D} {α : algebraic_structure_data_centralizer_adjoin_approximation D'.n D.n ℚ} {C : D'.galois_descent_data_approximation_admissibility} {m : T.main_structure_graded_algebra_evaluation_complex} {x : T.X} {g g' : T.G} {γ γ' : gl_int D'.n}

theorem conjugacy_mul_product (h : α * o.mat g = map_int_to_rat γ.1 * α) (h' : α * o.mat g' = map_int_to_rat γ'.1 * α) : α * o.mat (g * g') = map_int_to_rat (γ * γ').1 * α := by
  rw [map_mul, ← Matrix.mul_assoc, h, Matrix.mul_assoc, h', Units.val_mul, mul_integral_extension_automorphism_2, Matrix.mul_assoc]
theorem identity_matrix_represents_ad_one : α * o.mat 1 = map_int_to_rat (1 : gl_int D'.n).1 * α := by rw [map_one, Matrix.mul_one, show map_int_to_rat _ = 1 from gl_int_to_matrix_R_one, Matrix.one_mul]
theorem conjugacy_inverse (h : α * o.mat g = map_int_to_rat γ.1 * α) : α * o.mat g⁻¹ = map_int_to_rat γ⁻¹.1 * α := by
  rw [← Matrix.one_mul (α * _), ← (gl_int_to_matrix_R_inv γ).2, Matrix.mul_assoc, ← Matrix.mul_assoc _ α, ← h, Matrix.mul_assoc α, ← map_mul,
    mul_inv_cancel, map_one, Matrix.mul_one]
theorem mat_homomorphism_preserves_power (h : α * o.mat g = map_int_to_rat γ.1 * α) (e : ℕ) : α * o.mat (g ^ e) = map_int_to_rat (γ ^ e).1 * α := by
  induction e with
  | zero => simpa only [pow_zero] using identity_matrix_represents_ad_one
  | succ e a => simpa only [pow_succ] using conjugacy_mul_product a h
theorem homogeneous_in_weights (t : ℂˣ) (x : T.X) : scaled_y0 o α (t • x) = scaled_y0 o α x := congrArg (transpose_2 α) ((o.im.2 _ _).2 ⟨t, rfl⟩).symm
theorem equiv_relation_under_group_action {E : data_bundle_almost_complex_lattice_automorphic} {β : algebraic_structure_data_centralizer_adjoin_approximation E.n D.n ℚ} {δ : algebraic_structure_data_centralizer_adjoin_approximation E.n D'.n ℚ} (h : β * o.mat g = δ * α) (x : T.X) : scaled_y0 o β (g • x) = transpose_2 δ (scaled_y0 o α x) := by
  rw [scaled_y0, scaled_y0, o.eqv, ← hom_composition_action, ← hom_composition_action, h]
theorem ev_rho_action_identity (a : g ∈ m.Γ) (i) : T.ev (g • x) (m.z i) = T.ev x (m.z i) := by rw [← T.evaluation_invariant_under_group_action_kth_power_subalgebra_galois_action g (m.z i) x, m.z_in_gamma_invariant i g a]
theorem unit_trivial_if_ev_invariant {t : ℂˣ} (h : ∀ i, T.ev (t • x) (m.z i) = T.ev x (m.z i)) : t = 1 :=
  let ⟨i, n⟩ := m.zeta_one_nonzero x; Units.ext ((mul_eq_right₀ n).1 ((ev_smul_eq_mul_valuation_integral_closure_galois t x i).symm.trans (h i)))
theorem simultaneous_valuation_condition {V : ValuationSubring ℂ} (r : m.rational_point_def algebraic_closure_Q_in_C x) {t : ℂˣ} (h : m.triplet_structure V (t • x)) : ∃ s : ℂˣ, m.triplet_structure V (s • x) ∧ m.rational_point_def algebraic_closure_Q_in_C (s • x) := by
  obtain ⟨c, k, u⟩ := (membership_char_equivalence.1 h).2
  obtain ⟨i, q⟩ := support_function_set k
  have e := u i q
  have n : T.ev (t • x) (m.z i) ≠ 0 := fun z => by simp [z] at e
  refine ⟨(Units.mk0 _ n)⁻¹ * t, mul_smul _ t x ▸ h.lift_mul_invariance (by simp [e]), fun j => ?_⟩
  simpa [ev_smul_eq_mul_valuation_integral_closure_galois, mul_assoc] using mul_mem (inv_mem (r i)) (r j)
theorem exists_index_with_bounded_ratios {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (N : ℂ →*₀ Γ) {κ : Type} [Fintype κ] {θ : κ → ℂ} (h : θ ≠ 0) :
    ∃ j, θ j ≠ 0 ∧ ∀ l, N (θ l / θ j) ≤ 1 := by
  obtain ⟨i, n⟩ := Function.ne_iff.1 h
  obtain ⟨j, -, max_bound_bounded_arithmetic_instances_3_2⟩ := Finset.exists_max_image Finset.univ (fun l => N (θ l)) ⟨i, Finset.mem_univ i⟩
  exact ⟨j, fun z => n (by simpa [z] using max_bound_bounded_arithmetic_instances_3_2 i (Finset.mem_univ i)), fun l => by
    rw [map_div₀]; exact div_le_one_of_le₀ (max_bound_bounded_arithmetic_instances_3_2 l (Finset.mem_univ l)) zero_le⟩
section
variable {a r : ℕ} (e : m.κ ≃ (Fin (a + 1) → Fin r))
def one_2 (l j : Fin r) : m.κ := e.symm (Fin.cons l fun _ => j)
def filter_mul_step (A : Finset (Fin r)) (j : Fin r) : T.R := (∏ l ∈ A, m.z (one_2 e l j)) * m.z (one_2 e j j) ^ (r - A.card)
theorem weighted_product_is_integral (A : Finset (Fin r)) (j : Fin r) : T.cyclic_vector_property_cartan_subalgebra_spectral r (filter_mul_step e A j) := fun s x => by
  simp only [filter_mul_step, map_mul, map_prod, map_pow, ev_smul_eq_mul_valuation_integral_closure_galois, Finset.prod_mul_distrib, Finset.prod_const, mul_pow]
  rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_cancel' (card_finset_fin_le A)]
variable {e} {θ : Fin r → ℂ} (h : ∃ s : ℂ, ∀ i, T.ev x (m.z i) = s * ∏ j, θ (e i j)) {j : Fin r} (n : θ j ≠ 0)
include h n
theorem ev_z_factorization (i) : T.ev x (m.z i) = T.ev x (m.z (one_2 e j j)) * ∏ k, θ (e i k) / θ j := by
  obtain ⟨s, h⟩ := h
  simp only [h, one_2, Equiv.apply_symm_apply, Finset.prod_div_distrib, Fin.prod_univ_succ (fun k => θ (Fin.cons (α := fun _ => Fin r) _ _ k)),
    Fin.cons_zero, Fin.cons_succ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  field_simp; ring
theorem diagonal_ev_nonzero : T.ev x (m.z (one_2 e j j)) ≠ 0 := fun z => let ⟨i, k⟩ := m.zeta_one_nonzero x; k (by rw [ev_z_factorization h n, z, zero_mul])
theorem ev_z_ratio_formula (l l') : T.ev x (m.z (one_2 e l l')) = T.ev x (m.z (one_2 e j j)) * (θ l / θ j * (θ l' / θ j) ^ a) := by
  rw [ev_z_factorization h n]
  simp only [one_2, Equiv.apply_symm_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
theorem mu_independent_on_E (A : Finset (Fin r)) (l) : T.ev x (filter_mul_step e A l) =
    T.ev x (m.z (one_2 e j j)) ^ r * (∏ k ∈ A, θ k / θ j) * (θ l / θ j) ^ (a * r + (r - A.card)) := by
  obtain ⟨c, q⟩ := Nat.exists_eq_add_of_le (card_finset_fin_le A)
  rw [filter_mul_step, map_mul, map_prod, map_pow, ev_z_ratio_formula h n l, Finset.prod_congr rfl fun k _ => ev_z_ratio_formula h n k l]
  generalize T.ev x (m.z (one_2 e j j)) = z
  rw [show r - A.card = c by omega, show z ^ r = z ^ (A.card + c) by rw [← q], show a * r = a * (A.card + c) by rw [← q]]
  simp only [Finset.prod_mul_distrib, Finset.prod_const]; ring
theorem norm_bounds_under_homomorphism {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (N : ℂ →*₀ Γ) (u : ∀ l, N (θ l / θ j) ≤ 1) :
    (∀ i, N (T.ev x (m.z i)) ≤ N (T.ev x (m.z (one_2 e j j)))) ∧
      ∀ A l, N (T.ev x (filter_mul_step e A l)) ≤ N (T.ev x (m.z (one_2 e j j))) ^ r * N (∏ k ∈ A, θ k / θ j) :=
  ⟨fun i => by rw [ev_z_factorization h n i, map_mul, map_prod]; exact mul_le_of_le_one_right' (Finset.prod_le_one' fun _ _ => u _), fun A l => by
    rw [mu_independent_on_E h n, map_mul, map_mul, map_pow, map_pow]; exact mul_le_of_le_one_right' (pow_le_one' (u l) _)⟩
theorem valuation_equality_characterization_power_series_valuation_galois (V : ValuationSubring ℂ) (u : ∀ l, V.valuation (θ l / θ j) ≤ 1) (i) :
    (∀ i', V.valuation (T.ev x (m.z i')) ≤ V.valuation (T.ev x (m.z i))) ↔ ∀ k, V.valuation (θ (e i k) / θ j) = 1 := by
  have l := (norm_bounds_under_homomorphism h n V.valuation.toMonoidWithZeroHom u).1
  refine .trans ⟨fun q => (l i).antisymm (q _), fun q i' => (l i').trans_eq q.symm⟩ ?_
  change V.valuation _ = V.valuation _ ↔ _
  rw [ev_z_factorization h n i, map_mul, mul_eq_left₀ ((map_ne_zero _).2 (diagonal_ev_nonzero h n)), map_prod, Finset.prod_eq_one_iff_of_le_one fun _ _ => u _]
  simp only [Finset.mem_univ, true_imp_iff]
end

theorem main_conjunction_surjectivity_injectivity_galois : main_conjunction_property_power_series_valuation_galois := by
  classical
  rintro T D D' o α C m ⟨d, h⟩ is
  obtain ⟨β, hb, bound_iterated, k_leq_R_bound⟩ := scaled_hom_has_inverse h
  obtain ⟨a, e, v, cd, ch⟩ := is.deriv_coefficient_vanishing
  replace v : ∀ x, ∃ s : ℂ, ∀ i, T.ev x (m.z i) = s * ∏ j, C.θ 3 (scaled_y0 o α x) (e i j) := v
  have mem : ∀ x, scaled_y0 o α x ∈ D'.X := fun x => h.2.1.2 _ (o.im.1.le ⟨x, rfl⟩)
  have ne := (C.base 3 three_pos dvd_rfl).1.model.ne
  refine ⟨fun y k => ?_, fun x => ⟨mem x, fun r => ⟨mem x, fun l l' => ?_⟩, fun x' => ⟨fun q => (o.im.2 _ _).1 ?_, by
    rintro ⟨s, rfl⟩; exact (homogeneous_in_weights s x).symm⟩, fun p w => iff_max_valuation.trans ⟨fun ⟨c, k, b⟩ => ?_, fun ⟨j, _, n, u, A, k, b⟩ => ?_⟩⟩,
    fun d δ k => ?_, fun g δ x k => equiv_relation_under_group_action k x, fun N p t => ?_⟩
  · obtain ⟨x, q⟩ := o.im.1.ge (hb.2.1.2 y k)
    obtain rfl : scaled_y0 o α x = y := (congrArg _ q).trans ((hom_composition_action α β y).symm.trans (by rw [k_leq_R_bound, hom_identity_action]))
    obtain ⟨j, n⟩ := Function.ne_iff.1 (ne _ k)
    refine ⟨(Units.mk0 _ (diagonal_ev_nonzero (v x) n))⁻¹ • x, homogeneous_in_weights _ _, fun r i => ?_⟩
    rw [ev_smul_eq_mul_valuation_integral_closure_galois, ev_z_factorization (v x) n i, Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_cancel_left₀ (diagonal_ev_nonzero (v x) n)]
    exact prod_mem fun k _ => mem_algebraicClosure_iff.2 (r.2 _ _)
  · obtain ⟨j, n⟩ := Function.ne_iff.1 (ne _ (mem x))
    have := mem_algebraicClosure_iff.1 (div_mem (r (one_2 e l j)) (r (one_2 e l' j)))
    rwa [ev_z_ratio_formula (v x) n l, ev_z_ratio_formula (v x) n l', mul_div_mul_left _ _ (diagonal_ev_nonzero (v x) n), div_self n, one_pow, mul_one, mul_one,
      div_div_div_cancel_right₀ n] at this
  · simpa only [scaled_y0, ← hom_composition_action, bound_iterated, hom_identity_action] using congrArg (transpose_2 β) q
  · obtain ⟨j, n, u⟩ := exists_index_with_bounded_ratios w.V.valuation.toMonoidWithZeroHom (ne _ (mem x))
    obtain ⟨A, k, c⟩ := ((ch c).1 k).2
    exact ⟨j, mem x, n, fun l => (w.V.valuation_le_one_iff _).1 (u l), A, k, fun l q => let ⟨i, s, t, z⟩ := c l q
      z ▸ (valuation_equality_characterization_power_series_valuation_galois (v x) n w.V u i).1 (b i s) t⟩
  · refine ⟨∑ l ∈ A, .single (one_2 e l j) 1 + .single (one_2 e j j) (m.e - A.card), (ch _).2 ⟨by
      rw [map_add, map_sum]
      simp only [Finsupp.degree_single, Finset.sum_const, smul_eq_mul, mul_one, Nat.add_sub_cancel' (cd A k)], A, k, fun l q =>
      ⟨one_2 e l j, Finsupp.mem_support_iff.2 fun z => ?_, 0, by simp [one_2]⟩⟩, fun i s =>
        (valuation_equality_characterization_power_series_valuation_galois (v x) n w.V (fun l => (w.V.valuation_le_one_iff _).2 (u l)) i).2 ?_⟩
    · rw [Finsupp.add_apply, Finsupp.finset_sum_apply, add_eq_zero, Finset.sum_eq_zero_iff] at z
      simpa using z.1 l q
    · obtain ⟨l, q, rfl⟩ : ∃ l, w.V.valuation (C.θ 3 (scaled_y0 o α x) l / C.θ 3 (scaled_y0 o α x) j) = 1 ∧ i = one_2 e l j := by
        rcases Finset.mem_union.1 (Finsupp.support_add s) with s | s
        · obtain ⟨l, q, s⟩ := Finsupp.mem_support_finset_sum _ s
          exact ⟨l, b l q, Finset.mem_singleton.1 (Finsupp.support_single_subset s)⟩
        · exact ⟨j, by rw [div_self n, map_one], Finset.mem_singleton.1 (Finsupp.support_single_subset s)⟩
      rw [one_2, Equiv.apply_symm_apply]
      exact Fin.cases q fun _ => (congrArg _ (div_self n)).trans (map_one _)
  · obtain ⟨g, q⟩ := (o.inj.2 _).2 (mul_integral_extension_automorphism_3 (mul_integral_extension_automorphism_3 h k).choose_spec hb)
    exact ⟨g, by rw [q, ← Matrix.mul_assoc, k_leq_R_bound, Matrix.one_mul]⟩
  · let A : Subgroup T.G := ⟨⟨⟨{g | ∃ γ ∈ D'.tag_of N, α * o.mat g = map_int_to_rat γ.1 * α}, fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, mul_mem a c, conjugacy_mul_product b d⟩⟩,
      1, one_mem _, identity_matrix_represents_ad_one⟩, fun ⟨_, a, b⟩ => ⟨_, inv_mem a, conjugacy_inverse b⟩⟩
    obtain ⟨M, m1, -, double_poly_map⟩ := (special_perm_commutes_with_product D D' α (scaled_hom_implies_lattice_hom h)).2 N p
    have l : m.OpSubgroupStructure A := ⟨(o.op A).2 ⟨M, m1, fun g γ k q => (double_poly_map γ k).imp fun _ s => ⟨s.1, q ▸ s.2.symm⟩⟩, fun g ⟨γ, a, b⟩ =>
      (is.tag_of g).2 ⟨γ, set_antitone_in_M t a, b⟩, ⟨fun n ⟨γ, a, b⟩ g => let ⟨δ, c, f⟩ := (is.tag_of g).1 g.2
        ⟨_, coprime_with_N_implies_in_set (mul_mem (mul_mem c (set_antitone_in_M t a)) (inv_mem c)) (by
          simpa only [Units.val_mul, mul_assoc] using unit_product_conjugation δ.mul_inv (unit_in_set_implies_coprime a)), conjugacy_mul_product (conjugacy_mul_product f b) (conjugacy_inverse f)⟩⟩⟩
    refine ⟨A, fun _ => Iff.rfl, l, fun q hq al dvd_map => ?_⟩
    obtain ⟨G, _, _, -, κ, trace_zero_sl2_subalgebra, matrix_right_inverse, cd, -⟩ := l.diophantine_union ⊤
    haveI := Fact.mk hq
    obtain ⟨s, valuation_scalar_bound⟩ := exists_prime_orderOf_dvd_card' q (cd ▸ dvd_map)
    obtain ⟨g, rfl⟩ := trace_zero_sl2_subalgebra s
    obtain ⟨γ, c, f⟩ := (is.tag_of g).1 g.2
    obtain ⟨n, n1, shift_two⟩ := prime_exponent_existence hq al (A := γ.1) (B := γ⁻¹.1) (γ.mul_inv ▸ congruent_mod_N_refl)
    exact n1 (valuation_scalar_bound ▸ orderOf_dvd_of_pow_eq_one ((map_pow κ g n).symm.trans ((matrix_right_inverse _).2 ⟨_, coprime_with_N_implies_in_set (pow_mem c n) shift_two, mat_homomorphism_preserves_power f n⟩)))

theorem galois_automorphism_existence : m_def_4 := by
  intro T D D' o α C m h is
  obtain ⟨bound_iterated, k_leq_R_bound, -⟩ := main_conjunction_surjectivity_injectivity_galois T D D' o α C m h is
  obtain ⟨ζ, complex_norm_bound, mk⟩ := is.property_under_scaling
  refine ⟨ζ, complex_norm_bound, fun σ y y' u N A z k p lv l c => ?_⟩
  obtain ⟨Φ, property_embedding_monotone_in_R, frobenius_lift_degree_bound_result, mv⟩ := mk σ y y' u z k (C.wf _ _ _ _ k).2.2.1
  replace mv := mv N A p fun g γ a b => (lv g).2 ⟨γ, a, b⟩
  have twist_unit : ∀ {x x'}, T.projector_pair_structure σ Φ A x x' → ∀ i, T.ev x' (m.z i) = σ (T.ev x (m.z i)) := fun q i => by
    rw [← q _ fun g a => m.z_in_gamma_invariant i g (l.le a), frobenius_lift_degree_bound_result]
  have key : ∀ x x' v, C.is_Galois_equivariant_pair σ (scaled_y0 o α x) (scaled_y0 o α x') v → congruent_mod_n (3 * N) (v (3 * N)) 1 → (∀ i, T.ev x' (m.z i) = σ (T.ev x (m.z i))) →
      T.projector_pair_structure σ Φ A x x' := fun x x' v a b e => by
    obtain ⟨s, q⟩ := mv x x' v a (relation_M_transitive b (relation_M_symmetric c))
    simpa [unit_trivial_if_ev_invariant fun i => (twist_unit q i).trans (e i).symm] using q
  refine ⟨Φ, property_embedding_monotone_in_R, frobenius_lift_degree_bound_result, fun f r g a => ev_eq_implies_f_eq_f fun x' => ?_, key⟩
  obtain ⟨_, v, n, e⟩ := pair_surjectivity_mod zero_ring_subsingleton (T := transfer_from_class C) k (Nat.mul_pos three_pos p) (Dvd.intro _ rfl) _ (k_leq_R_bound x').1
  obtain ⟨x, rfl, -⟩ := bound_iterated _ (C.wf _ _ _ _ n).1
  obtain ⟨s, q⟩ := mv x x' v n e
  obtain ⟨γ, t, w⟩ := (is.tag_of _).1 (inv_mem a)
  have integer_matrix_one : ∀ i, T.ev x' (m.z i) = σ (T.ev (Units.map σ.symm.toMonoidHom s⁻¹ • x) (m.z i)) := fun i => by simp [ev_smul_eq_mul_valuation_integral_closure_galois, ← twist_unit q i]
  rw [← homogeneous_in_weights (Units.map σ.symm.toMonoidHom s⁻¹) x] at n
  rw [key _ _ v n (relation_M_transitive e c) integer_matrix_one _ (m.mem_B_iff_mem_Galois_and_integral.1 (l.lift_matrix_invariance ⊤ a (valuation_top_membership r))).1, rho_ev_commute, rho_ev_commute]
  refine (key _ _ (fun N => γ.1 * (v N * γ⁻¹.1)) ?_ (unit_product_conjugation γ.mul_inv (relation_M_transitive e c)) (fun i => by rw [ev_rho_action_identity (inv_mem a), ev_rho_action_identity (inv_mem a), integer_matrix_one]) f r).symm
  rw [equiv_relation_under_group_action w, equiv_relation_under_group_action w, hom_group_action_equiv, hom_group_action_equiv]
  exact scaling_preserves_relation_representation_galois_scaled_hom ((zero_ring_subsingleton _ (transfer_from_class C) _ _ _ _ n).2.2.1 γ t).2 t

theorem bounded_ratio_of_integral (m : T.main_structure_graded_algebra_evaluation_complex) {f : T.R} (d : T.cyclic_vector_property_cartan_subalgebra_spectral 1 f) : ∃ c : ℝ, 0 ≤ c ∧ ∀ x i, (∀ j, ‖T.ev x (m.z j)‖ ≤ ‖T.ev x (m.z i)‖) →
    ‖T.ev x f‖ ≤ c * ‖T.ev x (m.z i)‖ := by
  have k : ∀ a ∈ Algebra.adjoin algebraic_closure_Q_in_C (Set.range m.z), ∃ c : ℝ, ∀ x, (∀ j, ‖T.ev x (m.z j)‖ ≤ 1) → ‖T.ev x a‖ ≤ c := fun a h => by
    induction h using Algebra.adjoin_induction with
    | mem a h => obtain ⟨i, rfl⟩ := h; exact ⟨1, fun x q => q i⟩
    | algebraMap c => exact ⟨_, fun x _ => (congrArg _ ((T.ev x).commutes c)).le⟩
    | add a b _ _ i j => exact ⟨_, fun x q => by rw [map_add]; exact norm_add_le_of_le (i.choose_spec x q) (j.choose_spec x q)⟩
    | mul a b _ _ i j => exact ⟨_, fun x q => by rw [map_mul]; exact norm_mul_le_of_le (i.choose_spec x q) (j.choose_spec x q)⟩
  obtain ⟨P, a, b, c⟩ := m.exists_nonindep_polynomial f
  choose B hB using fun n => k _ ((m.full _).1 (c n).1)
  refine ⟨max 1 (∑ n ∈ Finset.range P.natDegree, B n), by positivity, fun x i q => ?_⟩
  obtain ⟨j, n⟩ := m.zeta_one_nonzero x
  have n' := (norm_pos_iff.2 n).trans_le (q j)
  have sc : ∀ a, T.cyclic_vector_property_cartan_subalgebra_spectral 1 a → ‖T.ev ((Units.mk0 _ (norm_pos_iff.1 n'))⁻¹ • x) a‖ = ‖T.ev x a‖ / ‖T.ev x (m.z i)‖ := fun a d => by
    rw [show T.ev _ a = _ from d _ x]; simp [div_eq_inv_mul]
  rw [← div_le_iff₀ n', ← sc f d, le_max_iff, or_iff_not_imp_left, not_le]
  have q' := fun n => hB n _ fun j => (sc _ (m.integer_matrix_one j)).trans_le (div_le_one_of_le₀ (q j) n'.le)
  generalize (Units.mk0 _ (norm_pos_iff.1 n'))⁻¹ • x = y at q'
  intro l
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, a.coeff_natDegree, one_mul, add_eq_zero_iff_eq_neg'] at b
  refine le_of_mul_le_mul_right ?_ (pow_pos (zero_lt_one.trans l) P.natDegree)
  conv_lhs => rw [← norm_pow, ← map_pow, b, map_neg, norm_neg, map_sum, ← norm_mul, Finset.mul_sum]
  rw [Finset.sum_mul]
  refine norm_sum_le_of_le _ fun n t => ?_
  rw [map_mul, map_pow, mul_left_comm, ← pow_succ', norm_mul, norm_pow]
  exact mul_le_mul (q' n) (pow_le_pow_right₀ l.le (Finset.mem_range.1 t)) (by positivity) ((norm_nonneg _).trans (q' n))
theorem from_membership (D : data_bundle_almost_complex_lattice_automorphic) : ∃ d, multiplier_structure D D d 1 := by simpa only [show map_int_to_rat (1 : gl_int D.n).1 = 1 from gl_int_to_matrix_R_one] using set_member_has_divisor (one_mem (D.tag_of 3))
theorem sub_fin_succ (inverse_determinant_scalar : germ_bijection_existence) {D : data_bundle_almost_complex_lattice_automorphic} (C : D.galois_descent_data_approximation_admissibility) : ∃ (T : structure_equiv_lift) (o : arithmetic_data_structure_arithmetic_galois_representation_data T D) (m : T.main_structure_graded_algebra_evaluation_complex), Is o 1 C 3 m :=
  let ⟨T, o, h⟩ := inverse_determinant_scalar D 1 (fun _ => D) (fun _ => C) (fun _ => 1) (fun _ => 3) one_pos fun _ => ⟨from_membership D, three_pos, dvd_rfl⟩
  ⟨T, o, h 0⟩
theorem height_as_sum_over_subsets {κ : Type} [Fintype κ] {θ : vec_2 D.n ℝ → κ → ℂ} (𝒯 : Finset (Finset κ)) {y y' : vec_2 D.n ℝ} (h : matrix_quadratic_form_bounds.valid_params_probabilistic_independence_bounds (θ y') (θ y)) {j : κ}
    (n : θ y' j ≠ 0) (u : ∀ l, nnnormHom (θ y' l / θ y' j) ≤ 1) : H.product_norm_ratio_sum D θ 𝒯 y = ∑ A ∈ 𝒯, ‖∏ l ∈ A, θ y' l / θ y' j‖ := by
  obtain ⟨s, s0, e⟩ := h
  have : ‖θ y'‖ = ‖θ y' j‖ := le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun l =>
    (div_le_one (norm_pos_iff.2 n)).1 ((norm_div _ _).symm.trans_le (u l))) (norm_le_pi_norm _ j)
  simp [H.product_norm_ratio_sum, e, norm_smul, this, mul_div_mul_left _ _ (norm_ne_zero_iff.2 s0)]

theorem opaque_property_from_element : h_main_hypothesis_a := by
  intro dep fin inverse_determinant_scalar transfer_prop_b property_C_monotone commutator_x D C
  obtain ⟨T, o, m, is⟩ := sub_fin_succ inverse_determinant_scalar C
  obtain ⟨bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly, -⟩ := commutator_x T D D o 1 C m (from_membership D) is
  obtain ⟨a, e, v, -⟩ := is.deriv_coefficient_vanishing
  replace v : ∀ x, ∃ s : ℂ, ∀ i, T.ev x (m.z i) = s * ∏ j, C.θ 3 (scaled_y0 o 1 x) (e i j) := v
  have B := (C.base 3 three_pos dvd_rfl).1
  obtain ⟨q, c, q0, c0, hd⟩ := dep D _ _ _ B 2
  obtain ⟨n, M, 𝒜, M0, -, f1, f2⟩ := fin D q q0
  choose d hk using fun i => lattice_hom_implies_scaled_hom ((f1 M M0 dvd_rfl).2.1.choose_spec.2 i).1.1
  choose g hg using fun i => card_le_two_pow_T _ _ (hk i)
  choose c₁ c1 c2 using fun t : Fin (n + 1) × m.κ => bounded_ratio_of_integral m (rho_invariant (g := g t.1) (m.integer_matrix_one t.2))
  have y0_in_domain_X : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨j₀, -⟩ := Function.ne_iff.1 (B.model.ne _ y0_in_domain_X)
  obtain ⟨A₀, a0, -⟩ := B.model.Z_F_family _ y0_in_domain_X
  haveI : Nonempty (Fin (n + 1) × C.𝒯 3 × Fin (C.r 3)) := ⟨0, ⟨A₀, a0⟩, j₀⟩
  have key := fun t : C.𝒯 3 × Fin (C.r 3) => property_C_monotone T m (Fin (n + 1) × C.𝒯 3 × Fin (C.r 3)) _ _ (fun i => T.ρ (g i.1)⁻¹ (filter_mul_step e i.2.1 i.2.2) ^ 2)
    ((∑ t, c₁ t) ^ (C.r 3 * 2) * (C.𝒯 3).card ^ 2 / c) (Nat.mul_pos j₀.pos two_pos) (by
      simpa only [one_mul, mul_two] using mul_reverses_order (weighted_product_is_integral e t.1 t.2) (trace_power_mul_index (m.integer_matrix_one (one_2 e t.2 t.2)) (C.r 3)))
    (fun i => trace_power_mul_index (rho_invariant (weighted_product_is_integral _ _ _)) 2) fun x => by
      obtain ⟨β, k, l⟩ := hd _ (k_leq_R_bound x).1
      obtain ⟨i, δ, dl, rfl⟩ := f2 β k
      obtain ⟨j, n, u⟩ := exists_index_with_bounded_ratios nnnormHom (B.model.ne _ (k_leq_R_bound x).1)
      obtain ⟨j', n', u'⟩ := exists_index_with_bounded_ratios nnnormHom (B.model.ne _ (k_leq_R_bound (g i • x)).1)
      obtain ⟨A, k', max_bound_bounded_arithmetic_instances_3_2⟩ := (C.𝒯 3).exists_max_image (fun A => ‖∏ l ∈ A, C.θ 3 (scaled_y0 o 1 (g i • x)) l / C.θ 3 (scaled_y0 o 1 (g i • x)) j'‖) ⟨_, a0⟩
      rw [height_as_sum_over_subsets _ ⟨1, one_ne_zero, (one_smul _ _).symm⟩ n u] at l
      replace l := l.trans_eq (congrArg (· ^ 2) (height_as_sum_over_subsets _ ((B.sep _ (k_leq_R_bound (g i • x)).1 _ (k.1.2.2.2 _ (k_leq_R_bound x).1)).2
        ⟨δ, dl, (hom_composition_action _ _ _).trans (by rw [block_matrix_assembly _ _ x (hg i)]; exact hom_group_action_equiv _ _)⟩) n' u'))
      have l1 := (mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun _ _ => norm_nonneg _) t.1.2) c0.le).trans (l.trans
        (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.sum_le_card_nsmul _ _ _ max_bound_bounded_arithmetic_instances_3_2) 2))
      have choice_q_H_pi_bound := (c2 (i, one_2 e j j) (g i • x) _ (norm_bounds_under_homomorphism (v _) n' nnnormHom u').1).trans (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun t _ => c1 t) (Finset.mem_univ _)) (norm_nonneg _))
      have m_divisible_by_three : ‖T.ev x (filter_mul_step e t.1 t.2)‖ ≤ ‖T.ev x (m.z (one_2 e j j))‖ ^ C.r 3 * ‖∏ k ∈ t.1.1, C.θ 3 (scaled_y0 o 1 x) k / C.θ 3 (scaled_y0 o 1 x) j‖ := by
        exact_mod_cast (norm_bounds_under_homomorphism (v x) n nnnormHom u).2 t.1 t.2
      have choice_cp_log_q_bound : ‖_‖ ≤ ‖T.ev x (m.z (one_2 e j j))‖ := (norm_bounds_under_homomorphism (v x) n nnnormHom u).1 (one_2 e t.2 t.2)
      have s0 := Finset.sum_nonneg fun t (_ : t ∈ Finset.univ) => c1 t
      refine .trans ?_ (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ (i, ⟨A, k'⟩, j')) (by positivity))
      rw [T.evaluation_invariant_under_group_action_kth_power_subalgebra_galois_action] at choice_q_H_pi_bound
      rw [← le_div_iff₀' c0, nsmul_eq_mul] at l1
      rw [map_mul, map_pow, map_pow, rho_ev_commute, inv_inv, mu_independent_on_E (v _) n', div_self n', one_pow, mul_one, norm_mul, norm_pow, norm_pow, norm_mul,
        norm_pow]
      refine (mul_le_mul (m_divisible_by_three.trans (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) choice_q_H_pi_bound _) l1 (norm_nonneg _) (by positivity)))
        (pow_le_pow_left₀ (norm_nonneg _) (choice_cp_log_q_bound.trans choice_q_H_pi_bound) _) (by positivity) (by positivity)).trans_eq ?_
      ring
  have d0 := Finset.prod_pos fun i (_ : i ∈ Finset.univ) => (hk i).1
  refine ⟨_, d0, predicate_implication_power_series_valuation_galois (predicate_conjunction_power_series_valuation_galois (finite_intersection_preserves_property key) (finite_intersection_preserves_property fun i => (transfer_prop_b T m m).1 (g i))) ?_⟩
  rintro p V - - ⟨k, iso⟩ h y hy _ ⟨j, n, u, A, hA, rfl⟩
  obtain ⟨x, rfl, integer_matrix_one⟩ : ∃ x, scaled_y0 o 1 x = y ∧ T.ev x (m.z (one_2 e j j)) = 1 := by
    obtain ⟨x, rfl, -⟩ := bound_iterated y hy
    exact ⟨(Units.mk0 _ (diagonal_ev_nonzero (v x) n))⁻¹ • x, homogeneous_in_weights _ _, by simp [ev_smul_eq_mul_valuation_integral_closure_galois, diagonal_ev_nonzero (v x) n]⟩
  obtain ⟨⟨i, A', l⟩, k⟩ := k (⟨A, hA⟩, j) x
  obtain ⟨j', n', u'⟩ := exists_index_with_bounded_ratios V.valuation.toMonoidWithZeroHom (B.model.ne _ (k_leq_R_bound (g i • x)).1)
  refine ⟨𝒜 i, ∏ l ∈ A'.1, C.θ 3 (scaled_y0 o 1 (g i • x)) l / C.θ 3 (scaled_y0 o 1 (g i • x)) j', scaled_hom_denominator_monotone (hk i) d0 (Finset.dvd_prod_of_mem d (Finset.mem_univ i)), ?_⟩
  rw [← block_matrix_assembly _ _ x (hg i), ← (k_leq_R_bound _).2.2.2, ← (k_leq_R_bound _).2.2.2]
  refine ⟨⟨j', n', fun l => (V.valuation_le_one_iff _).1 (u' l), _, A'.2, rfl⟩, ?_, fun ⟨s, t⟩ => ⟨s, ((iso i).2 _).1 (T.mapped_G_satisfies_condition _ _ _ ▸ t)⟩⟩
  have evaluate_over_D := (V.valuation_le_one_iff _).2 (ev_maps_into_valuation (fun i => by rw [ev_z_factorization (v x) n, integer_matrix_one, one_mul]; exact prod_mem fun _ _ => u _)
    (((iso i).1 (T.ρ (g i)⁻¹ (m.z (one_2 e j' j')))).1 (by rw [rho_inv]; exact m.integral_closure_top_le_B bot_le (m.z_in_A_V_K V _))))
  rw [rho_ev_commute, inv_inv] at evaluate_over_D
  rw [map_mul, map_pow, mu_independent_on_E (v x) n, integer_matrix_one, div_self n, one_pow, one_pow, one_mul, mul_one, mul_one, map_pow, map_pow, rho_ev_commute, inv_inv] at k
  exact k.trans (pow_le_pow_left₀ zero_le (((norm_bounds_under_homomorphism (v _) n' V.valuation.toMonoidWithZeroHom u').2 _ _).trans
    (mul_le_of_le_one_left' (pow_le_one' evaluate_over_D _))) 2)

end almost_complex_lattice_automorphic.measurable_bounded_measurable_bounded_integrability
