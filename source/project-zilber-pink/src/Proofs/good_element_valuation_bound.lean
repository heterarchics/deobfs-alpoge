import Proofs.valuation_ring_residue_field

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_structure_and_integral_closure
open almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift almost_complex_lattice_automorphic.derivations_valuations_frobenius almost_complex_lattice_automorphic.derivations_valuations_frobenius.P almost_complex_lattice_automorphic.valuation_frobenius_approximation MvPowerSeries IsLocalRing Matrix
open scoped Classical
variable {T : structure_equiv_lift} {m : T.main_structure_graded_algebra_evaluation_complex} {V : ValuationSubring ℂ} {Δ : Subgroup T.G} {x : T.X} {η : T.G} {p : ℕ} {f : T.R} {I : separating_model_data m} {τ : root_system_parameters T}

theorem euler_operator (x : T.X) : ∃ ε, subspace_data_structure x ε ∧ ∀ j f, T.cyclic_vector_property_cartan_subalgebra_spectral j f → ε f = T.ev x f * j := ⟨.mk' (fun f => T.ev x ((T.indicator_nnreal_module_map_teichmuller f).derivative.eval 1))
  fun f g => by simp, ⟨fun f g => by simp [graded_map_eval_one, mul_comm, add_comm], fun a => by simp [Polynomial.algebraMap_apply]⟩,
  fun j f h => by simp [graded_map_of_graded_component h, Polynomial.derivative_monomial]⟩
theorem witt_jacobian_matrix (G : hypothesis_structure_nonzero_weights m V p) {κ : Type} [Field κ] {r : m.A V ⊤ →+* κ} {s δ Φ φ} (theta_specialization : compatible_family_truncated_gauge_approximation p r x s δ Φ φ) (c : bounded_spectrum_degree m V x I τ) {j : ℕ}
    (d : T.cyclic_vector_property_cartan_subalgebra_spectral j f) (i : lifting_data_pade_approximation_main V (τ f)) (z : V.valuation (T.ev x f) < 1) (n : ¬ ∀ b, V.valuation (coeff (.single b 1) (τ f)) < 1) :
    ∃ i, ∀ v, subspace_data_structure x v → (∀ b, v (m.z (I b)) ∈ V) → V.valuation (v f) < 1 → (∀ b, V.valuation (v (Φ i (m.z (I b)))) < 1) →
      ∀ b, V.valuation (v (m.z (I b))) < 1 := by
  obtain ⟨v, l, ⟨t1, t2⟩, sum_bounded_by_next_growth⟩ := theta_specialization.tg
  obtain ⟨ε, e1, e2⟩ := euler_operator x
  obtain ⟨_, _, _, -, h_mu_property⟩ := G.2
  have height_zero_real : ∀ a : V, residue V a = 0 ↔ V.valuation a.1 < 1 := fun a => (residue_eq_zero_iff a).trans (V.valuation_lt_one_iff a)
  have int_weight_to_lie : ∀ i, ε (m.z i) = T.ev x (m.z i) := fun i => by rw [e2 1 _ (m.integer_matrix_one i), Nat.cast_one, mul_one]
  have phi_equiv_frame : ∀ j i, ε (Φ j (m.z i)) = T.ev x (m.z i) := fun j i => by
    rw [e2 1 _ fun t y => show T.ev (t • y) (Φ j _) = _ * T.ev y (Φ j _) by
      rw [(theta_specialization.pf j).pb, (theta_specialization.pf j).pb, T.mapped_G_satisfies_condition, smul_smul, mul_comm (s j), mul_smul]
      exact m.integer_matrix_one i t _, (theta_specialization.pf j).pb, (theta_specialization.fix.2 j).1, Nat.cast_one, mul_one]
  let w : Fin (T.n + 1) → T.R →+ ℂ := Fin.cons ε fun i => (v i).toAddMonoidHom
  have nat_poly_bound_growth_bound_predicates : ∀ a, subspace_data_structure x (w a) := Fin.cases e1 fun i => ⟨t1 i, fun a => show v i _ = 0 by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, show v i 1 = 0 by simpa using t1 i 1 1, smul_zero]⟩
  let M : Fin T.n → Matrix (Fin (T.n + 1)) (Fin (T.n + 1)) V := fun j b' b =>
    ⟨_, (ring_hom_compatibility_transfer_structure_and_integral_closure (theta_specialization.pf j) c ((theta_specialization.fix.2 j).1.symm ▸ theta_specialization.fix.1) (one_point_measure_def m V (I b'))).1 (.single b 1)⟩
  have dt : ∀ u (h : subspace_data_structure x u) (q : ∀ b, u (m.z (I b)) ∈ V) g (i : lifting_data_pade_approximation_main V (τ g)), (residue V ∘ fun b => ⟨_, q b⟩) ⬝ᵥ
      (residue V ∘ fun b => ⟨_, i (.single b 1)⟩) = residue V ⟨u g, (interpolation_valuation_bound G c h i).1 q⟩ := fun u h q g i =>
    ((residue V).map_dotProduct _ _).symm.trans (congrArg _ (Subtype.ext ((map_sum V.subtype _ _).trans (shift_deriv G c h g).symm)))
  have q0 : ∀ b, ε (m.z (I b)) ∈ V := fun b => (int_weight_to_lie _).symm ▸ c.1.1 _
  have y0_in_domain_X : ¬ V.valuation (ε (m.z (I 0))) < 1 := fun o => c.2.1.elim fun a u => u.2.not_lt (by
    rw [h_lift_zmod, mul_left_comm, map_mul (T.ev x), ← int_weight_to_lie]
    exact valuation_mul_lt_one_of_le_lt_valuation_group_identities o (m.ev_preserves_valuation_on_integral_closure c.1.1 _ (mul_mem (m.aeval_monomial_in_V V a) (ideal_j_in_adic_topology G I))))
  refine (linear_combination_of_evaluations V V.toSubring (residue V) (fun a => (height_zero_real a).1) M (of fun b a => w a (m.z (I b))) (Ne.isUnit fun o => ?_)
    (fun j => Fin.cons 1 (l j)) (fun j => Matrix.ext fun b a => ?_) (fun _ => rfl) (fun j i o => (sum_bounded_by_next_growth j i).2.trans (if_neg o.symm))
    (fun j => ((sum_bounded_by_next_growth j j).2.trans (if_pos rfl)).trans_lt h_mu_property.div_p_in_V.1) (y := residue V ∘ fun b => ⟨_, q0 b⟩)
    (η := residue V ∘ fun b => ⟨_, i (.single b 1)⟩) (fun o => y0_in_domain_X ((height_zero_real _).1 (congrFun o 0))) (fun j => funext fun b =>
      (dotProduct_comm _ _).trans ((dt ε e1 q0 _ (ring_hom_compatibility_transfer_structure_and_integral_closure (theta_specialization.pf j) c ((theta_specialization.fix.2 j).1.symm ▸ theta_specialization.fix.1) (one_point_measure_def m V (I b))).1).trans
        (congrArg _ (Subtype.ext ((phi_equiv_frame j _).trans (int_weight_to_lie _).symm))))) (fun o => n fun b => (height_zero_real _).1 (congrFun o b))
    ((dt ε e1 q0 f i).trans ((height_zero_real _).2 ((congrArg _ (e2 j f d)).trans_lt (valuation_mul_lt_one_of_le_lt_valuation_group_identities z (natCast_mem V j)))))).imp fun j h u a q bound_iterated k_leq_R_bound b =>
      (height_zero_real ⟨_, q b⟩).1 (congrFun (h _ ((dt u a q f i).trans ((height_zero_real _).2 bound_iterated)) (funext fun b => (dotProduct_comm _ _).trans
        ((dt u a q _ (ring_hom_compatibility_transfer_structure_and_integral_closure (theta_specialization.pf j) c ((theta_specialization.fix.2 j).1.symm ▸ theta_specialization.fix.1) (one_point_measure_def m V (I b))).1).trans ((height_zero_real _).2 (k_leq_R_bound b))))) b)
  · obtain ⟨a, a0, a1⟩ := exists_mulVec_eq_zero_iff.2 o
    have k : ∀ g, ∑ i, a i * w i g = 0 := fun g => by
      simp only [shift_deriv G c (nat_poly_bound_growth_bound_predicates _) g, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun b _ => by
        simp only [← mul_assoc, ← Finset.sum_mul]
        exact mul_eq_zero_of_left ((dotProduct_comm a fun i => w i (m.z (I b))).trans (congrFun a1 b)) _
    have matrix_right_inverse := congrFun (t2 (a 0) (fun i => a i.succ) fun i => int_weight_to_lie i ▸ (Fin.sum_univ_succ _).symm.trans (k (m.z i)))
    have := k (m.z (I 0))
    rw [Fin.sum_univ_succ, Finset.sum_eq_zero fun i _ => mul_eq_zero_of_left (matrix_right_inverse i) _, add_zero] at this
    exact a0 (funext (Fin.cases ((mul_eq_zero.1 this).resolve_right fun o : ε _ = 0 => y0_in_domain_X (by rw [o, map_zero]; exact zero_lt_one)) matrix_right_inverse))
  · rw [mul_diagonal, mul_apply]
    refine ((Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans (shift_deriv G c (nat_poly_bound_growth_bound_predicates a) (Φ j (m.z (I b)))).symm).trans ?_
    exact Fin.cases ((phi_equiv_frame j _).trans ((mul_one _).trans (int_weight_to_lie _)).symm) (fun i => ((sum_bounded_by_next_growth j i).1 _).trans (mul_comm _ _)) a

variable (m V Δ x f) in
def equivariant_function_weight : Prop := f ∈ m.B V ⊥ ∧ (∀ y I τ, bounded_spectrum_degree m V y I τ → lifting_data_pade_approximation_main V (τ f)) ∧ divisibility_at_point V Δ x f
theorem equivariant_function_weight.map_submodule_by_linear (nat_log_eval : good_point_characterization_derivations_valuations_frobenius) (G : hypothesis_structure_nonzero_weights m V p) (iterate_f_bound : peirce_condition m V Δ) (h : equivariant_function_weight m V Δ x f) (a : η ∈ Δ) : equivariant_function_weight m V Δ x (T.ρ η f) :=
  ⟨((iterate_f_bound η a).1.1 f).2 h.1, fun y I τ c => ((nat_log_eval T m V p G ((1 : ℂˣ) • η⁻¹ • y)).1 ((one_smul ℂˣ (η⁻¹ • y)).symm ▸ ((iterate_f_bound _ (inv_mem a)).1.2 y).2 c.1)).elim
    fun _ ⟨_, c'⟩ => (error_bound_for_injective_evaluation G (fun x f => by rw [one_smul, rho_ev_commute]) c.2.2.1 c' ((iterate_f_bound η a).2 y I τ c) f).1 (h.2.1 _ _ _ c'),
    fun γ b t u => by rw [rho_ev_commute, T.mapped_G_satisfies_condition, ← mul_smul]; exact h.2.2 _ (mul_mem (inv_mem a) b) t u⟩
theorem main_result_step_one (nat_log_eval : good_point_characterization_derivations_valuations_frobenius) (etale_and_subring : subgroup_homomorphism_uniqueness) (eg : finite_set_extension_valuation_frobenius_approximation) (G : hypothesis_structure_nonzero_weights m V p) (iterate_f_bound : peirce_condition m V Δ) (le : m.Γ ≤ Δ) (pt : m.triplet_structure V x) (scaling_factor_existence : m.rational_point_def algebraic_closure_Q_in_C x)
    (h : equivariant_function_weight m V Δ x f) (a : η ∈ Δ) (c : bounded_spectrum_degree m V (η • x) I τ) {v} (d : subspace_data_structure (η • x) v) (q : ∀ b, v (m.z (I b)) ∈ V)
    (z : ∀ g ∈ m.A V ⊤, divisibility_at_point V Δ x g → V.valuation (v g) < 1) : V.valuation (v f) < 1 := by
  have k := fun γ (b : γ ∈ m.Γ) => h.map_submodule_by_linear nat_log_eval G iterate_f_bound (le b)
  obtain ⟨A, l, e, fx⟩ := eg T m V p G _ I τ c (is_rat_int_smul scaling_factor_existence η) {f} fun g b γ o => Finset.mem_singleton.1 b ▸ (k γ o).2.1 _ _ _ c
  have l' : m.OpSubgroupStructure A := ⟨l.1, l.2.1, l.2.2⟩
  obtain ⟨u, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero⟩ := existence_unit_valuation_one G l e c.1 (is_rat_int_smul scaling_factor_existence η)
  obtain ⟨_, _, _, -, h_mu_property⟩ := G.2
  have := m.quotient_Galois_finite l.1
  have := Fintype.ofFinite (m.quotient_Galois_by_subgroup A)
  have spec_inclusion_to_invertible_subalgebra : u * f ∈ m.B V A := mul_mem u1 (m.mem_B_iff_mem_Galois_and_integral.2 ⟨fx f (Finset.mem_singleton_self f), (m.mem_B_iff_mem_Galois_and_integral.1 h.1).2⟩)
  have s : ∀ γ ∈ m.Γ, V.valuation (T.ev (η • x) (T.ρ γ f) * v (T.ρ γ u)) < 1 := fun γ b => valuation_mul_lt_one_of_le_lt_valuation_group_identities
    (one_smul ℂˣ (η • x) ▸ (k γ b).2.2 η a 1 (map_one _)) ((interpolation_valuation_bound G c d ((etale_and_subring T m V p G A l.1 l.2.1 e).1 _ _ _ c _ (l'.lift_matrix_invariance V b u1))).1 q)
  have := z _ (h_mu_property.action_preserves_membership (dim_implies_structural_property (m := m) (m.mem_B_iff_mem_Galois_and_integral.1 spec_inclusion_to_invertible_subalgebra).1).1 (m.mem_B_iff_mem_Galois_and_integral.1 (sum_mem fun g _ => l'.lift_matrix_invariance V g.out.2 spec_inclusion_to_invertible_subalgebra)).2) fun γ b t o => by
    rw [map_sum]
    refine V.valuation.map_sum_lt one_ne_zero fun g _ => ?_
    rw [map_mul, map_mul, mul_comm]
    exact valuation_mul_lt_one_of_le_lt_valuation_group_identities ((k _ g.out.2).2.2 γ b t o) (main_structure_graded_algebra_evaluation_complex.ev_maps_into_valuation (homogeneous_in_weights o (((iterate_f_bound γ b).1.2 x).2 pt)).1 (l'.lift_matrix_invariance V g.out.2 u1))
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (QuotientGroup.mk 1)), bound_witness (m.mem_B_iff_mem_Galois_and_integral.1 spec_inclusion_to_invertible_subalgebra).1, map_add, map_sum, map_mul, d.1] at this
  have := V.valuation.map_sub_lt (V.valuation.map_sub_lt this (V.valuation.map_sum_lt (s := Finset.univ.erase (QuotientGroup.mk 1 : m.quotient_Galois_by_subgroup A))
    (f := fun g => v (T.ρ g.out.1 (u * f))) one_ne_zero fun g o => by
      rw [map_mul, d.1]
      exact V.valuation.map_add_lt (valuation_mul_lt_one_of_le_lt_valuation_group_identities (triple_product_of_t_minus_one_is_zero _ g.out.2 fun b => (Finset.mem_erase.1 o).1 ((QuotientGroup.out_eq' g).symm.trans
        (QuotientGroup.eq.2 (by simpa [Subgroup.mem_subgroupOf] using b)))) ((interpolation_valuation_bound G c d ((k _ g.out.2).2.1 _ _ _ c)).1 q))
        (s _ g.out.2))) (s 1 (one_mem _))
  simpa [double_submodule_via_product] using this
theorem div_p_in_V (nat_log_eval : good_point_characterization_derivations_valuations_frobenius) (etale_and_subring : subgroup_homomorphism_uniqueness) (eg : finite_set_extension_valuation_frobenius_approximation) (G : hypothesis_structure_nonzero_weights m V p) (iterate_f_bound : peirce_condition m V Δ) (le : m.Γ ≤ Δ) (scaling_factor_existence : m.rational_point_def algebraic_closure_Q_in_C x) (h : equivariant_function_weight m V Δ x f)
    (c : bounded_spectrum_degree m V x I τ) {s δ Φ} (pb : rho_structure s δ Φ) (fx : s • δ • x = x) (j : ∀ v, subspace_data_structure x v → (∀ b, v (m.z (I b)) ∈ V) → V.valuation (v f) < 1 →
      (∀ b, V.valuation (v (Φ (m.z (I b)))) < 1) → ∀ b, V.valuation (v (m.z (I b))) < 1) (a : η ∈ Δ) (a' : δ * η * δ⁻¹ ∈ Δ) {I' τ'}
    (c' : bounded_spectrum_degree m V (η • x) I' τ') {v} (d : subspace_data_structure (η • x) v) (q : ∀ b, v (m.z (I' b)) ∈ V)
    (z : ∀ g ∈ m.A V ⊤, divisibility_at_point V Δ x g → V.valuation (v g) < 1) (z' : ∀ i, V.valuation (v (Φ (m.z i))) < 1) (i : m.κ) :
    V.valuation (v (m.z i)) < 1 := by
  have d' := d.comp (T.ρ η) fun g => T.evaluation_invariant_under_group_action_kth_power_subalgebra_galois_action η g x
  obtain ⟨I₂, τ₂, c₂⟩ := (nat_log_eval T m V p G _).1 (((iterate_f_bound _ a').1.2 x).2 c.1)
  rw [← rho_inv η (m.z i)]
  refine (interpolation_valuation_bound G c d' ((iterate_f_bound _ (inv_mem a)).2 _ _ _ c i)).2 (j _ d' (fun b => (interpolation_valuation_bound G c' d ((iterate_f_bound η a).2 _ _ _ c' _)).1 q)
    (main_result_step_one nat_log_eval etale_and_subring eg G iterate_f_bound le c.1 scaling_factor_existence (h.map_submodule_by_linear nat_log_eval G iterate_f_bound a) a c' d q z) fun b => ?_)
  have := (interpolation_valuation_bound G c₂ (d.comp Φ fun g => (pb _ g).trans (by rw [conj_frame_map_up_to_sign fx])) ((iterate_f_bound _ a').2 _ _ _ c₂ (I b))).2 fun b => z' _
  exact (congrArg (V.valuation <| v ·) (show T.ρ η (Φ (m.z (I b))) = Φ (T.ρ (δ * η * δ⁻¹) (m.z (I b))) by
    rw [rho_equivariance pb, show δ⁻¹ * (δ * η * δ⁻¹) * δ = η by group])).trans_lt this

end almost_complex_lattice_automorphic.transfer_structure_and_integral_closure
