import Proofs.evaluation_adjoin_invariance

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.galois_analytic_division_framework.B
open almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift.main_structure_graded_algebra_evaluation_complex almost_complex_lattice_automorphic.cell_lifting_data.T
variable {T : structure_equiv_lift} {m : T.main_structure_graded_algebra_evaluation_complex} {V : ValuationSubring ℂ} {A : Subgroup T.G} {K : IntermediateField ℚ ℂ} {p : ℕ} {G : T.X → ℂ}

theorem etale_orthogonality {A B : Type} [CommRing A] [CommRing B] {f : A →+* B} {t : B} (h : ((algebraMap B (Localization.Away t)).comp f).Etale) :
    ∃ (n : ℕ) (ι : Type) (_ : Fintype ι) (x y : ι → B), ∀ φ ψ : B →+* ℂ, φ t ≠ 0 → ψ t ≠ 0 → φ.comp f = ψ.comp f →
      (φ = ψ → ∑ i, φ (x i) * ψ (y i) = φ t ^ n * ψ t ^ n) ∧ (φ ≠ ψ → ∑ i, φ (x i) * ψ (y i) = 0) := by
  letI := ((algebraMap B (Localization.Away t)).comp f).toAlgebra
  haveI : Algebra.Etale A (Localization.Away t) := RingHom.etale_algebraMap.1 h
  obtain ⟨τ, a, b⟩ := Algebra.FormallyUnramified.iff_exists_tensorProduct.1
    (inferInstance : Algebra.FormallyUnramified A (Localization.Away t))
  obtain ⟨S, rfl⟩ := TensorProduct.exists_finset τ
  obtain ⟨⟨_, n, rfl⟩, c⟩ := IsLocalization.exist_integer_multiples_of_finite (.powers t) (Sum.elim (fun i : S => i.1.1) fun i : S => i.1.2)
  choose z c using c
  refine ⟨n, S, inferInstance, z ∘ .inl, z ∘ .inr, fun φ ψ u v e => ?_⟩
  letI := (φ.comp f).toAlgebra
  let φ' : Localization.Away t →ₐ[A] ℂ := ⟨IsLocalization.Away.lift t u.isUnit, fun _ => IsLocalization.Away.lift_eq _ _ _⟩
  let ψ' : Localization.Away t →ₐ[A] ℂ := ⟨IsLocalization.Away.lift t v.isUnit, fun a =>
    (IsLocalization.Away.lift_eq _ _ _).trans (RingHom.congr_fun e a).symm⟩
  have i : ∀ s, φ' (algebraMap B _ s) = φ s := IsLocalization.Away.lift_eq t u.isUnit
  have j : ∀ s, ψ' (algebraMap B _ s) = ψ s := IsLocalization.Away.lift_eq t v.isUnit
  have k : ∑ i, φ (z (.inl i)) * ψ (z (.inr i)) = φ t ^ n * ψ t ^ n * ∑ i ∈ S, φ' i.1 * ψ' i.2 := by
    rw [← Finset.sum_coe_sort S, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← i (z _), ← j (z _), c, c, Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, i, j, map_pow, map_pow, mul_mul_mul_comm]; rfl
  refine ⟨fun q => k.trans ?_, fun q => k.trans (mul_eq_zero_of_right _ (by_contra fun n => q (RingHom.ext fun s => ?_)))⟩
  · subst q
    rw [show ∑ i ∈ S, φ' i.1 * ψ' i.2 = 1 by simpa using congrArg φ' b, mul_one]
  · have := congrArg (Algebra.TensorProduct.productMap φ' ψ') (a (algebraMap B _ s))
    rw [map_mul, map_zero, mul_eq_zero, or_iff_left (by simpa using n)] at this
    exact (by simpa [sub_eq_zero, i, j] using this : ψ s = φ s).symm
variable {π : Matrix (Fin (T.n + 1)) m.κ ℤ} {s : m.κ → ℤ} (h : m.good_function_structure_probabilistic_independence_bounds V K π s p) (hp : p.Prime)
include h hp
theorem combine_2 {a : m.A V ⊤} (n : a ∉ m.closure_transfer_across_spans V ⊤) : ∃ x, m.triplet_structure V x ∧ m.rational_point_def algebraic_closure_Q_in_C x ∧ V.valuation (T.ev x a) = 1 := by
  obtain ⟨w, u⟩ := h.exists_valuation
  letI := (T.ι.comp (algebraMap algebraic_closure_Q_in_C T.R)).toAlgebra
  let r : Option m.κ → m.A V ⊤ := fun o => o.elim a fun i => ⟨_, m.z_in_A_V_K V i⟩
  obtain ⟨y, one_le_y_x, y2⟩ := existence_of_pqc_system (K := algebraic_closure_Q_in_C) w hp.ne_zero (by simpa using (u.valuation_lt_one_algebra_map_iff_valuation_integral_element_comap p).2 (by simpa using h.div_p_in_V.1))
    (fun o => T.ι (r o)) fun o => (u _).1
  have h_zero_set_cover : ∀ o, w.valuation (T.ι (r o)) = 1 → V.valuation (y o) = 1 := fun o q =>
    (unit_mul_mem_iff V ((u.ring_hom_agreement_on_vanishing_elements _).1 (y2 o).1)).2 fun l => q.not_lt ((y2 o).2.1 ((u.valuation_lt_one_algebra_map_iff_valuation_integral_element_comap _).2 l))
  obtain ⟨c, k, v⟩ := h.exists_chi_unit_valuation u
  replace v := fun i q => h_zero_set_cover (some i) ((valuation_of_monomial_product_valuation_integral_closure_galois T.ι w (fun i => (u (r (some i))).1) c).1 v i q)
  obtain ⟨x, e⟩ := m.exists_shift_adjusting (MvPolynomial.aeval fun o => (r o).1) ((Algebra.ofId algebraic_closure_Q_in_C ℂ).comp (MvPolynomial.aeval y)) m.op.1 (fun P =>
    (Algebra.adjoin_le (S := symplectic_structure m.Γ) (Set.range_subset_iff.2 fun o => m.integral_closure_K_mem_Galois (r o).2)) ((Algebra.adjoin_range_eq_range_aeval _ _).ge ⟨P, rfl⟩))
    (fun P z => by
      have := MvPolynomial.comp_aeval_apply (f := fun o => (r o).1) (⟨T.ι, fun _ => rfl⟩ : T.R →ₐ[algebraic_closure_Q_in_C] T.Ω) P
      rw [z, map_zero] at this
      rw [AlgHom.comp_apply, one_le_y_x _ this.symm, map_zero]) (fun i => .X (some i)) (fun i => MvPolynomial.aeval_X _ _)
    ⟨c, k, fun i q => by simpa using unit_val_ne_zero (v i q)⟩
  replace e : ∀ o, T.ev x (r o) = y o := fun o => by simpa using (e (.X o)).symm
  exact ⟨x, membership_char_equivalence.2 ⟨fun i => Set.mem_of_eq_of_mem (e (some i)) ((u.ring_hom_agreement_on_vanishing_elements _).1 (y2 _).1), c, k, fun i q => (congrArg _ (e (some i))).trans
    (v i q)⟩, fun i => Set.mem_of_eq_of_mem (e (some i)) (y _).2, (congrArg _ (e none)).trans (h_zero_set_cover none (u.lift_mul_invariance n))⟩
theorem invariant_finite_expansion {a : m.A V ⊤} (n : a ∉ m.closure_transfer_across_spans V ⊤) (k : G ∈ expressible_by_small_shifted_circuit T) (i : ∀ g ∈ m.Γ, ∀ x, G (g • x) = G x)
    (b : ∀ x, m.triplet_structure V x → m.rational_point_def algebraic_closure_Q_in_C x → V.valuation (T.ev x a) = 1 → G x ∈ V) :
    ∃ l : T.R →₀ ℂ, (∀ u ∈ l.support, l u ∈ V ∧ u ∈ m.A V ⊤) ∧ ∀ x, G x = ∑ u ∈ l.support, l u * T.ev x u := by
  classical
  obtain ⟨S, li, e⟩ := h.fderiv_re_eq_mul_re
  replace e := e ⊤ le_top
  have ind : ∀ (N : AddSubgroup T.R), S ⊆ N → (∀ c : algebraic_closure_Q_in_C, c.1 ∈ V → ∀ f ∈ N, c • f ∈ N) → ∀ f ∈ m.A V ⊤, f ∈ N := fun N a b f q =>
    Submodule.span_induction (p := fun f _ => f ∈ N) a (zero_mem _) (fun _ _ _ _ => add_mem) (by
      rintro ⟨_, c, q, rfl⟩ x _ r; exact Set.mem_of_eq_of_mem (Algebra.smul_def c x).symm (b c q.1 x r)) ((e f).1 q)
  obtain ⟨r, c, f, fx, q⟩ := invariant_element_finite_decomposition k i
  obtain ⟨l, l1, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination ℂ (v := fun f x => T.ev x f) (s := S) (x := G)).1 (by
    let N := ((Submodule.span ℂ ((fun f x => T.ev x f) '' S)).restrictScalars algebraic_closure_Q_in_C).comap (LinearMap.pi fun x => (T.ev x).toLinearMap)
    rw [show G = ∑ i, c i • fun x => T.ev x (f i) from funext fun x => by simp [q]]
    refine sum_mem fun i _ => Submodule.smul_mem _ _ (show f i ∈ N from ?_)
    obtain ⟨d, g, -, z⟩ := h.matrix_content (fx i)
    exact z ▸ N.smul_mem d (ind N.toAddSubgroup (fun _ t => Submodule.subset_span ⟨_, t, rfl⟩) (fun c _ _ => N.smul_mem c) _ g.2))
  have choice_q_H_pi_bound : ∀ u ∈ l.support, u ∈ m.A V ⊤ := fun u t => (e u).2 (Submodule.subset_span (l1 t))
  have ev : ∀ x, Finsupp.linearCombination ℂ (fun f x => T.ev x f) l x = ∑ u ∈ l.support, l u * T.ev x u := fun x => by
    simp [Finsupp.linearCombination_apply, Finsupp.sum]
  refine ⟨l, fun u t => ⟨?_, choice_q_H_pi_bound u t⟩, ev⟩
  obtain ⟨u₀, t₀, max_bound_bounded_arithmetic_instances_3_2⟩ := l.support.exists_max_image (fun u => V.valuation (l u)) ⟨u, t⟩
  have n₀ := Finsupp.mem_support_iff.1 t₀
  obtain ⟨d, d1, d2, d3⟩ := lift_zmod_equidistribution_approximation (V := V) (fun u : l.support => ⟨l u / l u₀, (V.valuation_le_one_iff _).1 (by
    rw [map_div₀]; exact div_le_one_of_le₀ (max_bound_bounded_arithmetic_instances_3_2 u u.2) zero_le)⟩) (Pi.single ⟨u₀, t₀⟩ 1) (by simp [Pi.single_apply, apply_ite Subtype.val, n₀])
  obtain ⟨ρ, r1, r2⟩ := LinearMap.exists_extend_of_notMem (0 : _ →ₗ[algebraic_closure_Q_in_C] algebraic_closure_Q_in_C) (li.notMem_span (l1 t₀)) 1
  have minimum_exponential_sum_implies_zero_derivative : ∀ u ∈ S, ρ u = if u = u₀ then 1 else 0 := fun u t => by
    split_ifs with z
    exacts [z ▸ r2, LinearMap.congr_fun r1 ⟨u, Submodule.subset_span ⟨u, ⟨t, z⟩, rfl⟩⟩]
  have g1 : ∑ u, d u • u.1 ∈ m.A V ⊤ := sum_mem fun u _ => Algebra.smul_def (d u) u.1 ▸ mul_mem (m.coeq_mem_span (d1 u)) (choice_q_H_pi_bound u u.2)
  obtain ⟨x, x1, c0_prime_bound, n0_times_c0_cubed_bound⟩ := combine_2 h hp (a := a * ⟨_, g1⟩) fun z => (h.p_prime_in_ring.mem_or_mem z).elim n fun z => by
    obtain ⟨w, u⟩ := h.exists_valuation
    obtain ⟨c, g, g2, eta2_over_eta3_cubed⟩ := h.matrix_content (m.integral_closure_K_mem_Galois g1)
    have := (u _).2.2 z
    simp only [eta2_over_eta3_cubed, Algebra.smul_def c, map_mul, u.lift_mul_invariance g2, mul_one, u.valuation_lt_one_algebra_map_iff_valuation_integral_element_comap] at this
    have analytic_zeta_polynomial_dependence_result : (ρ g).1 ∈ V := ind (V.toSubring.toAddSubgroup.comap ((Algebra.linearMap algebraic_closure_Q_in_C ℂ).comp ρ).toAddMonoidHom) (fun u t => by
      change (ρ u).1 ∈ V; rw [minimum_exponential_sum_implies_zero_derivative u t]; split_ifs; exacts [V.one_mem, V.zero_mem]) (fun c t f z => by
        change (ρ _).1 ∈ V; rw [map_smul]; exact mul_mem t z) _ g.2
    refine this.ne (product_valuation_one_factors ((V.valuation_le_one_iff _).1 this.le) analytic_zeta_polynomial_dependence_result ((congrArg _ ?_).trans d2)).1
    refine (congrArg Subtype.val ((ρ.map_smul c g).symm.trans (congrArg ρ eta2_over_eta3_cubed.symm))).trans ?_
    rw [map_sum, AddSubmonoidClass.coe_finset_sum]
    exact Finset.sum_congr rfl fun u _ => by simp [minimum_exponential_sum_implies_zero_derivative u (l1 u.2), Pi.single_apply, apply_ite Subtype.val, Subtype.ext_iff]
  obtain ⟨n0_times_c0_cubed_bound, delta_le_v0_times_two_pow_T⟩ := product_valuation_one_factors (m.ev_preserves_valuation_on_integral_closure x1.1 _ a.2) (m.ev_preserves_valuation_on_integral_closure x1.1 _ g1) ((congrArg _ (map_mul _ _ _)).symm.trans n0_times_c0_cubed_bound)
  have := d3 (fun u => ⟨_, m.ev_preserves_valuation_on_integral_closure x1.1 _ (choice_q_H_pi_bound u u.2)⟩) (fun u => mem_algebraicClosure_iff.2 (ev_is_algebraic_dense_approximation_module_transfer c0_prime_bound _)) (by simpa [Algebra.smul_def] using delta_le_v0_times_two_pow_T)
  simp only [div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_coe_sort _ fun u => l u * T.ev x u, ← ev, map_div₀] at this
  exact (V.valuation_le_one_iff _).1 ((max_bound_bounded_arithmetic_instances_3_2 u t).trans ((eq_of_div_eq_one this).ge.trans ((V.valuation_le_one_iff _).2 (b x x1 c0_prime_bound n0_times_c0_cubed_bound))))
omit h hp
theorem valuation_integral_condition_unconditional : valuation_integral_condition := by
  rintro T m V p ⟨hp, K, π, s, -, h⟩ A o le ⟨l, etale_and_subring⟩ u hu ⟨x₀, i₀, j₀⟩ r a f fx extract_witness_from_existential_bounded_field_degree_framework c k
  obtain ⟨n, ι, _, x, y, e⟩ := etale_orthogonality (etale_composition_from_away_map (etale_and_subring c k ⟨_, m.aeval_monomial_in_V V c⟩ rfl).1)
  rw [increment_as_rel] at e
  haveI := m.quotient_Galois_finite o
  haveI := Fintype.ofFinite (m.quotient_Galois_by_subgroup A)
  let F : T.X → ℂ := fun z => ∑ i, a i * T.ev z (f i)
  let γ : m.quotient_Galois_by_subgroup A → T.G := fun q => q.out.1⁻¹
  have g : ∀ q, γ q ∈ m.Γ := fun q => inv_mem q.out.2
  have fa : ∀ t ∈ A, ∀ z, F (t • z) = F z := fun t q z => by simp only [F, evaluation_group_action_invariant_valuation_subgroup_factorization (fx _) q]
  have rc : ∀ t f, (fun z => T.ev (t • z) f) ∈ expressible_by_small_shifted_circuit T := fun (t : T.G) f => Algebra.subset_adjoin ⟨T.ρ t⁻¹ f, by simp only [rho_ev_commute, inv_inv]⟩
  choose b bound_iterated k_leq_R_bound using fun i => invariant_finite_expansion h hp (a := ⟨u, hu⟩) (G := fun z => ∑ q, T.ev (γ q • z) (y i) * F (γ q • z))
    (fun z => (mv_to_univariate_eval_pointwise i₀.1 z).ne j₀) (Set.mem_of_eq_of_mem (by ext; simp [F]) (sum_mem fun q (_ : q ∈ Finset.univ) => mul_mem (rc (γ q) (y i))
      (sum_mem fun j (_ : j ∈ Finset.univ) => (expressible_by_small_shifted_circuit T).smul_mem (rc (γ q) (f j)) (a j)))) (fun t q z => Eq.symm (Fintype.sum_equiv
        (MulAction.toPerm (⟨t, q⟩ : m.Γ)) _ _ fun w => by
          obtain ⟨d, e⟩ := QuotientGroup.mk_out_eq_mul (A.subgroupOf m.Γ) (⟨t, q⟩ * w.out)
          have : γ (MulAction.toPerm (⟨t, q⟩ : m.Γ) w) • t • z = d.1.1⁻¹ • γ w • z := by
            rw [MulAction.toPerm_apply, ← MulAction.Quotient.coe_smul_out]; simp [γ, e, mul_smul]
          rw [this, fa d.1.1⁻¹ (A.inv_mem d.2), evaluation_group_action_invariant_valuation_subgroup_factorization (g := d.1.1⁻¹) (m.mem_B_iff_mem_Galois_and_integral.1 (y i).2).1 (A.inv_mem d.2)]))
    fun z q t v => sum_mem fun w _ => mul_mem (ev_maps_into_valuation (q.smul (g w)).1 (y i).2) (extract_witness_from_existential_bounded_field_degree_framework _ (q.smul (g w))
      (fun j => Set.mem_of_eq_of_mem (evaluation_group_action_invariant_valuation_subgroup_factorization (m.z_in_gamma_invariant j) (g w) z) (t j)) ((congrArg _ (evaluation_group_action_invariant_valuation_subgroup_factorization (m.integral_closure_K_mem_Galois hu) (g w) z)).trans v))
  have key : ∀ z, T.ev z (m.monomial_two_var c) ^ (n + n + 1) * F z = ∑ i, ∑ u ∈ (b i).support, b i u * T.ev z (m.monomial_two_var c * x i * u) := fun z => by
    by_cases z0 : T.ev z (m.monomial_two_var c) = 0
    · simp [z0]
    have monomial_to_poly := fun q => evaluation_group_action_invariant_valuation_subgroup_factorization (m.integral_closure_K_mem_Galois (m.aeval_monomial_in_V (K := ⊤) V c)) (g q) z
    replace e := fun q => e ((T.ev z : T.R →+* ℂ).comp (m.B V A).subtype) ((T.ev (γ q • z) : T.R →+* ℂ).comp (m.B V A).subtype) z0
      ((monomial_to_poly q).trans_ne z0) (RingHom.ext fun t => (evaluation_group_action_invariant_valuation_subgroup_factorization (f := (Subring.inclusion l t).1) (by rw [increment_as_rel]; exact m.integral_closure_K_mem_Galois t.2) (g q) z).symm)
    have i_two_ge_one : ∀ q, γ q ∈ A ↔ q = (1 : m.Γ) := fun q => by
      rw [← q.out_eq', QuotientGroup.eq, q.out_eq', mul_one]; rfl
    simp only [map_mul, mul_left_comm (b _ _), ← Finset.mul_sum, ← k_leq_R_bound, mul_assoc, pow_succ']
    simp only [Finset.mul_sum, ← mul_assoc (T.ev z (x _).1)]
    simp only [← Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_eq_single ((1 : m.Γ) : m.quotient_Galois_by_subgroup A) (fun q _ t => ?_) (by simp), ← Finset.sum_mul, fa _ ((i_two_ge_one _).2 rfl), pow_add]
    · exact congrArg (_ * ·) (congrArg (· * _) (((e _).1 (RingHom.ext fun t => (evaluation_group_action_invariant_valuation_subgroup_factorization (m.mem_B_iff_mem_Galois_and_integral.1 t.2).1 ((i_two_ge_one _).2 rfl) z).symm)).trans
        (congrArg (_ * · ^ n) (monomial_to_poly _))).symm)
    refine (Finset.sum_mul _ _ _).symm.trans (mul_eq_zero_of_left ((e q).2 fun w => t ((i_two_ge_one q).1 (m.stabilizer_implies_membership_in_A (x := z) o le (g q) fun f r => ?_))) _)
    obtain ⟨n, s⟩ := h.power_times_element_in_B hp r
    simpa [hp.ne_zero, eq_comm] using RingHom.congr_fun w ⟨_, s⟩
  let ε := (Fintype.equivFin (Σ i, (b i).support)).symm
  refine ⟨_, _, fun j => ⟨_, (bound_iterated _ _ (ε j).2.2).1⟩, fun j => ⟨_, mul_mem (mul_mem (l (m.aeval_monomial_in_V V c)) (x (ε j).1).2) (l (bound_iterated _ _ (ε j).2.2).2)⟩,
    fun z => (key z).trans (Eq.trans ?_ (ε.sum_comp fun j => b j.1 j.2 * T.ev z (m.monomial_two_var c * x j.1 * j.2)).symm)⟩
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => (Finset.sum_coe_sort _ _).symm

end almost_complex_lattice_automorphic.galois_analytic_division_framework.B
