import Proofs.adic_topology_properties
import Proofs.local_global_transfer
import Proofs.sieve_main_structure

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.pade_approximation_main.N
open Matrix filtration_structure_module_map_teichmuller_2 filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition IsLocalRing
open Ideal (mem_span_singleton)
open Ideal.Quotient (mk)
variable {D : data_bundle_almost_complex_lattice_automorphic} {𝒞 : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime] {e : p_adic_data_structure D 𝒞 p} {L : ℕ} {a : partition_data e L} {A : Type} [CommRing A] {U : p_ring e}

def has_unit_determinant_submatrix (a : partition_data e L) : Subring a.R where
  carrier := {c | ∀ i, a.d i c = 0}
  mul_mem' h k i := by simp [h i, k i]
  one_mem' i := by simp
  add_mem' h k i := by simp [h i, k i]
  zero_mem' i := map_zero _
  neg_mem' h i := by simp [h i]
theorem main_result {z} (h : z ∈ U.poly_degree_bound_structure) : (e.ι.comp z).comp U.j = e.ι := congrArg e.ι.comp h
theorem main_structure_holds (w : loc_global_hypotheses) : X.set_indicator_representation X.hensel_lift_structure := X.main_structure_holds almost_complex_lattice_automorphic.weight_decomposition_data.transfer_relation_c almost_complex_lattice_automorphic.weight_decomposition_data.lift_compat_map_eq almost_complex_lattice_automorphic.weight_decomposition_data.gl_int_to_matrix_R almost_complex_lattice_automorphic.weight_decomposition_data.special_theta_set w
variable (ha : a ∈ e.𝒜 L)
include ha
theorem is_evaluation_lift_propagation (h : IsHausdorff (project_onto_lie_g p A) A) (x : a.R →+* A) (δ : jacobian_criterion_structure A) (f) : δ (x f) = ∑ j, δ (x (a.t j)) * x (a.d j f) :=
  let ⟨_, l⟩ := modulus_exponent_shifted.lift_existence_hensel_lift_isometry_admissibility_2 e ha; (almost_complex_lattice_automorphic.weight_decomposition_data.lift_condition_for_members (modulus_exponent_shifted.lift_trivial_congruence e ha l)).error_bound_for_injective_evaluation pm δ f
theorem c_i_nonzero (x : a.R →+* U.S) {c} (h : ∀ i, a.d i c = 0) (δ : jacobian_criterion_structure U.S) : δ (x c) = 0 :=
  (is_evaluation_lift_propagation ha U.pad.2.toIsHausdorff x δ c).trans (by simp [h])
theorem transfer_of_approximation_property {n ε z} (h : has_relatively_compact_range U (n := n) ε z) (x : a.R →+* U.S) {i} {y y' : U.S →+* e.w.V} (u : y (ε i) = 1) (u' : y' (ε i) = 1)
    (j : y'.comp U.j = y.comp U.j) {s E} (o : a.is_pull_family (y.comp x) s E) : ∃ s E, a.is_pull_family (y'.comp x) s E :=
  a.ex _ _ s E o fun _ k => (h.at u' (c_i_nonzero ha x k)).trans (j ▸ (h.at u (c_i_nonzero ha x k)).symm)
theorem property_downward (κ : X.hensel_lift_structure e) (e1 : p_henselian_ring_conditions) (inc : ∀ (A : Type) [CommRing A] [IsDomain A] (g : sq_matrix _ A), (p : A) ∈ (⊥ : Ideal A).jacobson →
    Lie.is_good_transform e.H.L g → ∀ (F : Type) [Field F] (f : A →+* F), g.map f ∈ algebraic_group_decomposition.G e.H ⊤ (⊤ : Subring F) → henselian_generic_fiber_condition e.H g) {φ k} (l : matrix_degree_bounded.Lift a φ)
    (I : iterated_lift_data a U φ k) (u) (exists_derivative_operator : I.c.G = weight_condition_commute_frobenius p e.H e.μ U.S * u) : henselian_generic_fiber_condition e.H u := by
  obtain ⟨u', a', -, e'⟩ := I.ok.2.2
  obtain rfl := regular_element_cancellation_weight_support_and_adic_conditions U.pad.1 (exists_derivative_operator.symm.trans e')
  obtain ⟨i_two_ge_one, -, -, _, ⟨Y, t, rfl⟩, cm⟩ := I.fr
  obtain ⟨def_delta_applied_term, one_le_y_x⟩ := κ.implies_conditions ha (κ.prime_span_is_prime U.pad) t.1 (X.good_matrix_ideal_congruence t)
  refine ⟨a'.1, fun F _ f => ?_⟩
  obtain ⟨𝔪, m1, double_poly_map⟩ := Ideal.exists_le_maximal _ (RingHom.ker_ne_top f)
  obtain ⟨z, s, rfl⟩ := (e1 p _ _ U (option_degree_weight κ.leaf_2 _)).2.2.1 𝔪 m1
  have b_jacobi_identity : ∀ {A : Type} [CommRing A], p_adic_complete_regular p A → (p : A) ∈ (⊥ : Ideal A).jacobson := fun h => (h.2.le_jacobson_bot _) pm
  have iY := inc _ _ (b_jacobi_identity κ.w_is) (map_weight_support_and_adic_conditions_3 def_delta_applied_term z).1 _ (residue _) (by
    rw [show (Y.map z).map (residue _) = (1 : sq_matrix _ _).map ((residue _).comp z) from Matrix.ext fun i j =>
      Ideal.Quotient.eq.2 (map_sub z _ _ ▸ κ.maximal_ideal_eq_span_p_group_congruence_and_maximal_ideal.ge (computable_pred_nat_le_computable_function_closure_5 z pm (one_le_y_x i j))), Matrix.map_one _ (map_zero _) (map_one _)]
    exact one_mem _)
  let τ := e.w.V.subtype.comp e.ι
  have valuation_prime_not_dvd := inc _ _ (b_jacobi_identity κ.w_is) (map_weight_support_and_adic_conditions_3 a' z).1 ℂ τ (by
    obtain ⟨g, hg, eg⟩ := e.full_system_cond.inr L a ha φ ((e.ι.comp z).comp I.x) l
    obtain ⟨-, -, g', hg', h_teichmuller_eq⟩ := κ.rel ℂ ⊤ τ (fun _ => trivial) _ (i_two_ge_one.2 ℂ (τ.comp z))
    have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 K.hasDerivAt_product_scaled.ne_zero
    have v := congrArg (·.map (τ.comp z)) cm
    simp only [exists_derivative_operator, Matrix.map_mul, map_weight_support_and_adic_conditions_4] at v
    have t : e.H.nat_poly_bound_growth_bound_predicates e.μ (Units.mk0 _ p0) * weight_condition_commute_frobenius p e.H e.μ ℂ = (p : ℂ) • 1 := by
      rw [frobenius_lift_framework.graded_structure.nat_poly_bound_growth_bound_predicates, weight_condition_commute_frobenius, diagonal_mul_diagonal, smul_one_eq_diagonal]
      refine congrArg _ (funext fun i => ?_)
      rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, ← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.2 (abs_le.1 (dot_product_bounded_by_one e.toapprox_condition_A i)).2),
        ← zpow_add₀ p0, add_sub_cancel, zpow_one]
    have hT : e.H.nat_poly_bound_growth_bound_predicates e.μ (Units.mk0 _ p0) ∈ algebraic_group_decomposition.G e.H ⊤ (⊤ : Subring ℂ) :=
      Submonoid.mem_sup_left (S := algebraic_group_decomposition.T e.H ⊤) (Submonoid.subset_closure ⟨_, _, trivial, trivial, rfl⟩)
    convert mul_mem hT
      (mul_mem (mul_mem (i_two_ge_one.2 ℂ ((τ.comp z).comp I.c.φ)) (mul_mem (iY.2 ℂ τ) hg)) hg') using 1
    refine smul_right_injective _ p0 ?_
    simp only []
    rw [← mul_smul_comm, ← smul_mul_assoc, ← mul_smul_comm, ← mul_smul_comm, ← eg]
    refine Eq.trans ?_ (congrArg (fun s => _ * (s * g')) v)
    rw [mul_assoc, h_teichmuller_eq, mul_one, ← mul_assoc, t, smul_one_mul]
    rfl)
  have := RingHom.ker_isPrime f
  exact (inc (U.S ⧸ RingHom.ker f) _ (Ideal.mem_jacobson_bot.2 fun r => by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
    simpa using (Ideal.mem_jacobson_bot.1 (b_jacobi_identity U.pad) r).map (mk (RingHom.ker f))) (map_weight_support_and_adic_conditions_3 a' (mk (RingHom.ker f))).1 _
    (Ideal.Quotient.lift _ ((residue _).comp z) fun _ v => (residue_eq_zero_iff _).2 (κ.maximal_ideal_eq_span_p_group_congruence_and_maximal_ideal.ge (double_poly_map v))) (valuation_prime_not_dvd.2 _ (residue _))).2 F f.kerLift
omit ha

theorem count_in_set (leaf_2 : loc_global_hypotheses) (el : formal_etale_algebraic_uniqueness) (quarter_min : theta_functoriality) (eps : etale_standard_property) (e1 : p_henselian_ring_conditions) (e2 : p_henselian_separation_property) (g_inverse_lipschitz : p_henselian_dual_basis) (inc : jacobson_radical_condition) (existence_lift_and_compatibility_witt_vector_factorization : main_inductive_statement_pade_approximation_main) (main_result_combined_congruence_adic_lifting : inductive_step_statement_pade_approximation_main) : m_def_7 :=
  ((main_structure_holds leaf_2).tower_le_prod ((X.ev_as_linear_map inc).tower_le_prod ((X.ev_as_linear_map existence_lift_and_compatibility_witt_vector_factorization).tower_le_prod (X.ev_as_linear_map main_result_combined_congruence_adic_lifting)))).mono fun {D _ p _} e ⟨κ, ⟨_, inc⟩, ⟨_, existence_lift_and_compatibility_witt_vector_factorization⟩, _, main_result_combined_congruence_adic_lifting⟩ M countable_mv_polynomial a ha => by
  classical
  have w := option_degree_weight leaf_2 e.toLoc
  obtain ⟨-, -, complex_coeq_id, -, commutator_maps_B_to_L, -, trace_zero_sl2_subalgebra, -⟩ := leaf_2.2 p e.toLoc
  obtain ⟨B, y, opaque_satisfies_relation_at_tau, b⟩ := base_three_property_automorphism_valuation_transfer (W := e.W) quarter_min w.1 ⟨a.list_to_fin_function, a.exists_compl_x⟩ a.etale_and_subring
  obtain ⟨n, ε, z, h⟩ := ring_hom_agreement_on_vanishing_elements w e1 e2 g_inverse_lipschitz B
  have matrix_right_inverse : ∀ (A : Type) [CommRing A] (j : e.W →+* A) (ξ : a.R →+* A), IsAdicComplete (project_onto_lie_g p A) A → differential_matrix_data A → ∀ c ∈ has_unit_determinant_submatrix a, ξ c ∈ j.range :=
    fun A _ j ξ c q f k => by
      obtain ⟨v, ⟨rfl, rfl⟩, -⟩ := b A j ξ c
      exact (one_point_case_split_teichmuller_lift_aggregation h.1 q v).elim fun i t => ⟨_, (h.at t (c_i_nonzero ha y k)).symm⟩
  refine ⟨fun c k => ⟨fun x => matrix_right_inverse _ _ x complex_coeq_id.2 domain_no_idempotents c k, fun A _ j x P q => matrix_right_inverse A j x P.2 (prime_adic_hausdorff_no_idempotents P.2.toIsHausdorff q) c k⟩, ?_,
    fun U x nb => ⟨fun A _ v c q => ?_, fun T hT z s o ho E f on u => ?_, fun φ k l hu => ?_⟩⟩
  · let G := Finset.univ.filter fun i => ∃ s E, a.is_pull_family ((e.ι.comp (z i)).comp y) s E
    obtain ⟨U, π, h1, h2, -, -, h5⟩ := (e1 p _ _ B w).2.2.2.2.1 (∑ i ∈ G, ε i)
    refine ⟨U, π.comp y, ⟨fun i => (congrArg π (opaque_satisfies_relation_at_tau i)).trans (h1.2 i), fun v j => ?_⟩, fun A _ j ξ c ⟨poly_family, s, E, o, k⟩ => ?_⟩
    · obtain ⟨i, m, t⟩ := Finset.exists_ne_zero_of_sum_ne_zero (map_sum (v.comp π) ε G ▸ (h2.map v).ne_zero :)
      obtain ⟨s, E, o⟩ := (Finset.mem_filter.1 m).2
      exact transfer_of_approximation_property ha h y ((congrArg e.ι (h.2 i).2.1).trans (map_one _)) ((domain_no_idempotents.2 _ ((h.1.idem i).map _)).resolve_left t)
        (((h1.pair_element v).trans j).trans (main_result (h.2 i).1).symm) o
    · obtain ⟨v, ⟨rfl, rfl⟩, matrix_of_pair_index⟩ := b A j ξ c
      obtain ⟨v₀, ⟨rfl, j₀⟩, -⟩ := b _ e.ι poly_family complex_coeq_id.2
      obtain ⟨i₀, t⟩ := one_point_case_split_teichmuller_lift_aggregation h.1 domain_no_idempotents v₀
      have t : ∀ c ∈ has_unit_determinant_submatrix a, v₀ (y c) = e.ι (z i₀ (y c)) := fun c k => j₀ ▸ h.at t (c_i_nonzero ha y k)
      obtain ⟨r, q, u⟩ := h5 A v c (by
        rw [map_sum, Finset.sum_subset G.subset_univ fun i m g => ?_, ← map_sum, h.1.complete, map_one]
        · exact isUnit_one
        obtain ⟨c, m, g⟩ : ∃ c ∈ has_unit_determinant_submatrix a, ¬ (p : e.W) ∣ (z i).comp y c - (z i₀).comp y c := by
          by_contra! q
          exact g (Finset.mem_filter.2 ⟨m, a.ex _ _ s E o fun c k => (congrArg e.ι (b.lift_commute_and_matrix_identity w
            ((Ideal.Quotient.isDomain_iff_prime _).1 (e.full_system_cond.phi _ a ha).1) κ.lift_p_exists commutator_maps_B_to_L.1 h (has_unit_determinant_submatrix a) (fun _ => c_i_nonzero ha y)
            (fun c k i => a.list_to_fin_function.1 (by simpa using k i)) q c k)).trans (t c k).symm⟩)
        obtain ⟨r, q, q'⟩ := k c m
        obtain rfl := inclusion_map_injective_pade_approximation_main _ (q.trans (t c m))
        refine ((is_unit_of_not_dvd_maximal w.2.1 w.2.2.1 g).map (v.comp B.j)).mul_left_eq_zero.1 ?_
        rw [map_sub, mul_sub, sub_eq_zero]
        exact ((map_mul v _ _).symm.trans (congrArg v ((h.2 i).2.2 _ (c_i_nonzero ha y m))).symm).trans
          ((map_mul v _ _).trans (congrArg _ q')))
      subst q
      exact ⟨r, ⟨rfl, (h1.pair_element r).symm⟩, fun r' ⟨q, q'⟩ => u _ (matrix_of_pair_index _ ⟨q, (h1.pair_element _).trans q'⟩)⟩
  · obtain ⟨n, ε, z, h⟩ := ring_hom_agreement_on_vanishing_elements w e1 e2 g_inverse_lipschitz U
    obtain ⟨i, t⟩ := one_point_case_split_teichmuller_lift_aggregation h.1 (prime_adic_hausdorff_no_idempotents c q) v
    obtain ⟨s, E, o⟩ := nb.2 _ (main_result (h.2 i).1)
    exact ⟨_, s, E, o, fun c k => ⟨_, rfl, h.at t (c_i_nonzero ha x k)⟩⟩
  · obtain ⟨π, ⟨rfl, j⟩, -⟩ := b U.S U.j x U.pad.2
    have h0 : parabolic_automorphism_structure B U π := ⟨j, fun i => (congrArg π (opaque_satisfies_relation_at_tau i)).symm.trans (nb.1 i)⟩
    obtain ⟨V, ρ, h1, h2, -, -, h5⟩ := (e1 p _ _ U w).2.2.2.2.1 f
    obtain ⟨v, q, -⟩ := h5 _ (e.ι.comp z) complex_coeq_id.2 (u.map e.ι)
    obtain ⟨r, unit_valuation_one_implies_isometry, k⟩ := up complex_coeq_id.2 el eps w e1 g_inverse_lipschitz (fun c m => (X.element_divides_prime_power _ complex_coeq_id.1.ne_zero m).imp fun _ t =>
      t (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self c) _)) (fun c => (trace_zero_sl2_subalgebra c).imp fun _ => (X.max_bound_bounded_arithmetic_instances_3_2 _ _).2) (h0.comp h1) v
    obtain ⟨n, c, g, t⟩ := b.gen r
    have t : ∀ ζ : B.S →+* e.w.V, ζ.comp B.j = e.ι → (p : e.w.V) ∣ ζ r - ∑ l, e.ι (c l) * ζ.comp y (g l) := fun ζ j => by
      simpa [← j] using map_dvd_2 ζ (mem_span_singleton.1 t)
    obtain ⟨α, ξ, E', al, h_valid_index, u'⟩ := e.full_system_cond.unit_sum M countable_mv_polynomial a ha T hT _ o ho E n (fun l => e.ι (c l)) g on
      (isUnit_of_isUnit_mod_p_pow complex_coeq_id.2 ((congrArg IsUnit (DFunLike.congr_fun q (π r))).mp unit_valuation_one_implies_isometry) (dvd_sub_comm.1 (t ((e.ι.comp z).comp π) ((h0.pair_element _).trans (main_result s)))))
    obtain ⟨ζ, ⟨rfl, j'⟩, -⟩ := b _ e.ι ξ complex_coeq_id.2
    obtain ⟨z', rfl⟩ := k ζ j' (isUnit_of_isUnit_mod_p_pow complex_coeq_id.2 u' (t ζ j'))
    exact ⟨α, E', z'.comp ρ, al, (h0.pair_element _).symm.trans j', h_valid_index, h2.map z'⟩
  · have ok := modulus_exponent_shifted.lift_trivial_congruence e ha l
    obtain ⟨I, rfl⟩ := (existence_lift_and_compatibility_witt_vector_factorization _ _ _ ok _ rfl _ U w κ.lift_p_exists).1 x nb.1 hu
    exact main_result_combined_congruence_adic_lifting _ _ _ ok _ rfl _ U w κ.lift_p_exists I k (property_downward ha κ e1 inc l I)

end almost_complex_lattice_automorphic.pade_approximation_main.N
