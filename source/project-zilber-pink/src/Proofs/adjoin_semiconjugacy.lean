import Proofs.subspace_eigenvalue_closure
import Proofs.integer_adjugate_lattice

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_integrality_spectral.B
open Matrix NumberField Module L weight_decomposition_proximity.padic_centralizer_bound
open frobenius_lift_framework (rule_entry map_int_to_rat is_clearable_by_scaling OpSubgroupStructure)
open E (vector_field_and_frame_conditions valuation_det_bounds theta_linear_map arc_relation_property)
open lie_adjugation_intertwining hiding transcendental_witness field_data weight_data_structure_analytic_structural_axioms
open weight_decomposition_proximity (Val lifting_condition_integrality_embedding_bounded transcendental_witness p_adic_val)
open matrix_determinant_diophantine_approximation (map_ofReal_formula)
open Filter Topology
section
variable {n : ℕ} {L : structure_alt_jac n} {F : Type} [Field F]
theorem semiconjby_adjoin_extension {W : sq_matrix n F} {S : Set (sq_matrix n F)} {𝒜 : Subalgebra F (sq_matrix n F)} (h : ∀ b ∈ S, ∃ a ∈ 𝒜, SemiconjBy W a b) :
    ∀ x ∈ Algebra.adjoin F S, ∃ a ∈ 𝒜, SemiconjBy W a x := fun x m => by
  induction m using Algebra.adjoin_induction with
  | mem x m => exact h x m
  | algebraMap r => exact ⟨_, 𝒜.algebraMap_mem r, (Algebra.commutes r W).symm⟩
  | add _ _ _ _ p q => exact p.elim fun a p => q.elim fun b q => ⟨_, add_mem p.1 q.1, p.2.add_right q.2⟩
  | mul _ _ _ _ p q => exact p.elim fun a p => q.elim fun b q => ⟨_, mul_mem p.1 q.1, p.2.mul_right q.2⟩
theorem semiconj_poly_eval {W A B : sq_matrix n F} (h : SemiconjBy W A B) (P : Polynomial F) : SemiconjBy W (Polynomial.aeval A P) (Polynomial.aeval B P) := by
  induction P using Polynomial.induction_on' with
  | add _ _ p q => rw [map_add, map_add]; exact p.add_right q
  | monomial k r => rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial]
                    exact SemiconjBy.mul_right (Algebra.commutes r W).symm (h.pow_right k)
theorem adjoin_element_preserves_invariant_subspace {g x : sq_matrix n F} {V : is_symplectic_form n F} (h : ∀ a ∈ V, g *ᵥ a ∈ V) (m : x ∈ Algebra.adjoin F {g}) : ∀ a ∈ V, x *ᵥ a ∈ V := by
  induction m using Algebra.adjoin_induction with
  | mem x m => exact m ▸ h
  | algebraMap r => exact fun a p => by rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]; exact V.smul_mem r p
  | add _ _ _ _ p q => exact fun a u => by rw [add_mulVec]; exact add_mem (p a u) (q a u)
  | mul _ _ _ _ p q => exact fun a u => by rw [← mulVec_mulVec]; exact p _ (q a u)
theorem mem_ad_stabilizer_iff {V : is_symplectic_form n F} {a : vec_2 n F} : a ∈ top_divides_y0 L V ↔ ∀ b ∈ V, ad L F a *ᵥ b ∈ V := by
  simp only [top_divides_y0, Submodule.mem_iInf, Submodule.mem_comap, mulVecLin_apply, ad_antisymmetric_simultaneous_diagonalization_lie a, neg_mem_iff]
theorem minpoly_separable_under_semiconjugacy {W A x x' : sq_matrix n ℂ} {P : Polynomial ℂ} (s : P.Separable) (e : Polynomial.aeval A P = 0) (m : x' ∈ Algebra.adjoin ℂ {A})
    (u : IsUnit W) (h : SemiconjBy W x' x) : (minpoly ℂ x).Separable := by
  have := (Module.End.isSemisimple_of_squarefree_aeval_eq_zero (f := toLinAlgEquiv' A) s.squarefree (by
    rw [Polynomial.aeval_algHom_apply, e, map_zero])).of_mem_adjoin_singleton
      ((AlgHom.map_adjoin_singleton toLinAlgEquiv'.toAlgHom A).le ⟨x', m, rfl⟩)
  refine (PerfectField.separable_iff_squarefree.2 (minpoly.algEquiv_eq toLinAlgEquiv' x' ▸ this.minpoly_squarefree)).of_dvd
    (minpoly.dvd _ _ (u.mul_left_eq_zero.1 ?_))
  rw [← (semiconj_poly_eval h _).eq, minpoly.aeval, mul_zero]
theorem spectrum_bound_via_adjoint {J} (left_kernel_of_one_minus_eps : J ∈ special_mu_set L) {g ε : sq_matrix n ℂ} {a : vec_2 n ℂ} (m : g ∈ Algebra.adjoin ℂ {ad L ℂ a}) (h : parabolic_automorphism_structure L g) (u : IsUnit g)
    (e : ε * ε = ε) (c : Commute ε (ad L ℂ a)) : matrix_spectrum_cardinality (ε * g + (1 - ε)) ≤ matrix_spectrum_cardinality (ε * ad L ℂ a) := by
  obtain _ | n := n
  · exact (matrix_spectrum_cardinality_bound _).trans (Nat.zero_le _)
  obtain ⟨x, x0, hx⟩ : ∃ x, x ≠ 0 ∧ ad L ℂ a *ᵥ x = 0 :=
    (eq_or_ne a 0).elim (fun o => ⟨1, one_ne_zero, by rw [o, ad_zero_simultaneous_diagonalization_lie, zero_mulVec]⟩) fun o => ⟨a, o, ad_self_zero a⟩
  have f : g *ᵥ x = x := ad_L_injective_char_zero left_kernel_of_one_minus_eps (u.mul_right_cancel ((h x).symm.trans (Algebra.commute_of_mem_adjoin_singleton_of_commute m
    (sub_eq_zero.1 (by rw [← ad_antisymmetry_lie_algebra_adjoint_properties, hx, ad_zero_simultaneous_diagonalization_lie]) : _ * _ = _).symm).eq.symm))
  rw [Algebra.adjoin_singleton_eq_range_aeval] at m
  obtain ⟨P, rfl : Polynomial.aeval _ P = g⟩ := m
  have t : ∀ A : sq_matrix (n + 1) ℂ, Polynomial.aeval A P = Polynomial.aeval A P.divX * A + P.coeff 0 • 1 := fun A => by
    conv_lhs => rw [← P.divX_mul_X_add]
    simp [Algebra.algebraMap_eq_smul_one]
  rw [t, add_mulVec, ← mulVec_mulVec, hx, mulVec_zero, zero_add, smul_mulVec, one_mulVec] at f
  rw [smul_left_injective ℂ x0 (f.trans (one_smul _ x).symm), one_smul] at t
  have s : SemiconjBy ε (ad L ℂ a) (ε * ad L ℂ a) := by rw [SemiconjBy, mul_assoc, ← c.eq, ← mul_assoc, e]
  rw [show ε * _ + (1 - ε) = Polynomial.aeval (ε * ad L ℂ a) P by
      rw [t, t (ε * _), ← mul_assoc, ← (semiconj_poly_eval s _).eq, mul_add, mul_assoc, mul_one]; abel,
    matrix_spectrum_cardinality, spectrum.map_polynomial_aeval_of_nonempty _ _ (spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ _)]
  exact Set.ncard_image_le (finite_spectrum _)
theorem generalized_eigenspace_commutation {V : nat_le_mul_class n} {a : vec_2 n ℂ} : a ∈ top_divides_y0 L (cons_bit V) ↔ a ∈ cons_bit (top_divides_y0 L V) := by
  refine ⟨fun h => lie_algebra_galois_descent.2 fun φ => Submodule.mem_iInf _ |>.2 fun x => Submodule.mem_iInf _ |>.2 fun m => ?_, fun h =>
    Submodule.span_le.2 ?_ h⟩
  · have := lie_algebra_galois_descent.1 (neg_mem (mem_ad_stabilizer_iff.1 h (Rat.castHom ℂ ∘ x) (Submodule.subset_span ⟨x, m, rfl⟩))) φ
    rw [← ad_antisymmetric_simultaneous_diagonalization_lie, ← map_ad_map] at this
    exact (congrArg (· ∈ V) (funext fun i => by simp [mulVec, dotProduct, ← Rat.smul_def])).mp this
  · rintro _ ⟨a, p, rfl⟩
    refine mem_ad_stabilizer_iff.2 (Submodule.span_le (p := (cons_bit V).comap (mulVecLin _)).2 ?_)
    rintro _ ⟨b, q, rfl⟩
    exact Submodule.subset_span ⟨_, mem_ad_stabilizer_iff.1 p b q, (matrix_vec_mul_map_commutes (Rat.castHom ℂ) _ b).trans (by rw [map_ad_map]; rfl)⟩
theorem sub_measure_pow_scaling {l m : ℕ} [Fact l.Prime] {g : sq_matrix n ℚ_[l]} {a} (h : auxiliary_structure_hypotheses_transcendence_flatness_framework L (g ^ m) a) (o : 0 < m) : auxiliary_structure_hypotheses_transcendence_flatness_framework L g a :=
  h.elim fun j h => ⟨m * j, mul_pos o h.1, by simpa only [← pow_mul, mul_assoc] using h.2⟩
end
theorem spectrum_bound_via_idempotent_submonoid (max_bound_bounded_arithmetic_instances_3_2 : spectrum_cardinality_limit_preservation_lie_adjugation_intertwining) {n l : ℕ} [Fact l.Prime] (L : structure_alt_jac n) {F : Type} [Field F] [CharZero F] [IsAlgClosed F] (κ : ℚ_[l] →+* F)
    {ν : AbsoluteValue F ℝ} (c : ∀ x, ν (κ x) = ‖x‖) {ε : sq_matrix n F} (e : ε * ε = ε) (𝒯 : Submonoid (sq_matrix n ℚ_[l])) {m}
    (h : ∀ g ∈ 𝒯, Commute ε (g.map κ) ∧ (spectrum F (ε * g.map κ + (1 - ε))).ncard ≤ m) :
    ∀ A ∈ Submodule.span F {A | ∃ g ∈ 𝒯, ∃ a, auxiliary_structure_hypotheses_transcendence_flatness_framework L g a ∧ A = ε * ad L F (κ ∘ a)}, (spectrum F A).ncard ≤ m := fun A p => by
  let := ν.toNormedField
  replace c := (AddMonoidHomClass.isometry_of_norm κ c).continuous
  refine max_bound_bounded_arithmetic_instances_3_2 F n m ⟨⟨(fun g : sq_matrix n ℚ_[l] => ε * g.map κ + (1 - ε)) '' 𝒯, ?_⟩, 1, one_mem 𝒯, by simp⟩ (fun j => κ (l ^ j))
    (fun j => (map_ne_zero κ).2 (pow_ne_zero j (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)))
    (map_zero κ ▸ (c.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one))
    (by rintro _ ⟨g, a, rfl⟩; exact (h g a).2) A (Submodule.span_mono ?_ p)
  · rintro _ _ ⟨g, a, rfl⟩ ⟨g', b, rfl⟩
    exact ⟨g * g', mul_mem a b, by simp only [idempotent_convex_combination_product_special e (h g a).1, Matrix.map_mul]⟩
  rintro _ ⟨g, b, a, ⟨j, -, t⟩, rfl⟩
  rw [← map_ad_map]
  refine ⟨_, fun i => ⟨g ^ (j * l ^ i), pow_mem b _, rfl⟩, ((((continuous_const (y := ε)).matrix_mul (continuous_id.matrix_map c)).tendsto _).comp t).congr
    fun i => ?_⟩
  have : ∀ (s : ℚ_[l]) (X : sq_matrix n ℚ_[l]), (s⁻¹ • (X - 1)).map κ = (κ s)⁻¹ • (X.map κ - 1) := fun s X =>
    Matrix.ext fun a b => by simp [one_apply, apply_ite κ]
  simp only [Function.comp, id, this, mul_smul_comm, mul_sub, mul_one]
  congr 1; abel
theorem lip_value_monotonicity (field_descent_valuation_3 : F.field_descent_valuation) {D : data_bundle_almost_complex_lattice_automorphic} {U y} (t : D.stewart_theorem_identity U y) (u : U ≤ D.minimal_sub_object y) : top_divides_y0 D.L (D.minimal_sub_object y) ≤ top_divides_y0 D.L (closure_transfer_across_spans D U) := fun a p => by
  have b : D.minimal_sub_object y ≤ top_divides_y0 D.L U := sInf_le ⟨fun x p x' q => mem_ad_stabilizer_iff.2 fun b r => by
    rw [ad_antisymmetry_lie_algebra_adjoint_properties, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
    exact sub_mem (mem_ad_stabilizer_iff.1 p _ (mem_ad_stabilizer_iff.1 q b r)) (mem_ad_stabilizer_iff.1 q _ (mem_ad_stabilizer_iff.1 p b r)), toR_mem_span_toR.2 fun φ => mem_ad_stabilizer_iff.2 fun b r =>
      ad_map_linear_eq φ y b ▸ toR_mem_span_toR.1 (t.1.2.2 b r) φ⟩
  have c : U ≤ U.comap (ad D.L ℚ a).mulVecLin := ((field_descent_valuation_3 D U y).2 t).2.1.ge.trans (Submodule.span_le.2 (by
    rintro _ ⟨x, q, x', r, rfl⟩
    have := add_mem (mem_ad_stabilizer_iff.1 (b (mem_ad_stabilizer_iff.1 p x (u q))) x' r) (neg_mem (mem_ad_stabilizer_iff.1 (b (mem_ad_stabilizer_iff.1 p x' (u r))) x q))
    rwa [← ad_antisymmetric_simultaneous_diagonalization_lie, ad_antisymmetry_lie_algebra_adjoint_properties, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_add_cancel] at this))
  refine mem_ad_stabilizer_iff.2 (Submodule.span_le (p := (closure_transfer_across_spans D U).comap (mulVecLin _)).2 ?_)
  rintro _ ⟨ω, q, x, r, rfl⟩
  exact Submodule.subset_span ⟨ω, q, _, c r, by simp only [mulVecLin_apply, mulVec_mulVec, q a]⟩
section
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {k : vector_field_and_frame_conditions} {y : vec_2 D.n ℝ} (R : galois_representation_structure_valuation_integrality_spectral C k y) {σ : bounded_chart_structure k} {l : ℕ} [Fact l.Prime] {ε : sq_matrix D.n ℂ} {u}
theorem abs_bound (h : C.is_Galois_equivariant_pair σ.1 y y u) : weight_decomposition_proximity.structure_good_function.matrix_entrywise_analytic_analytic_matrix_implicit_function (R.ϱ l σ) u := fun i j N o => by simpa [theta_linear_map, map_int_to_rat] using (R.lim σ u h l).2 N o i j
theorem ultralimit (h : C.is_Galois_equivariant_pair σ.1 y y u) : structure_good_function u (R.ϱ l σ) := tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j =>
  tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun m => by
    simpa [norm_sub_rev] using abs_bound R (l := l) h i j _ (pow_pos (Fact.out : l.Prime).pos m))
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (Padic.norm_p_lt_one (p := l))))
open weight_decomposition_proximity.structure_good_function in
theorem valuation_comap_le {n : ℕ} {U : nat_le_mul_class n} {g : sq_matrix n ℚ_[l]} {u} (h : matrix_entrywise_analytic_analytic_matrix_implicit_function g u) (f : perm_agreeing_below u U U) (i : ℚ_[l] →+* ℂ) : ∀ a ∈ cons_bit U, g.map i *ᵥ a ∈ cons_bit U :=
  span_rational_lattice_le_submodule (K := ℂ) (P := (cons_bit U).comap (g.map i).mulVecLin) fun a m => by
    have k : g *ᵥ evaluate_over_D _ a ∈ Submodule.span ℚ_[l] ((fun x i => (x i : ℚ_[l])) '' (U : Set (vec_2 n ℚ))) := by
      refine (Submodule.closed_of_finiteDimensional _).closure_subset (Metric.mem_closure_iff.2 fun ε e => ?_)
      obtain ⟨N, p, q⟩ := property_R_monotone (l := l) e
      obtain ⟨b, bound_iterated, k_leq_R_bound⟩ := f N p a m
      refine ⟨_, Submodule.subset_span ⟨cast_vec_int_to_rat b, bound_iterated, rfl⟩, (dist_pi_lt_iff e).2 fun i => lt_of_le_of_lt ?_ q⟩
      rw [dist_eq_norm]
      exact norm_add_le_of_norm_le (h.fin_enum_to_poly_ring a i N p) (Q_to_B (k_leq_R_bound i)) (by simp [cast_vec_int_to_rat])
    show g.map i *ᵥ evaluate_over_D ℂ a ∈ cons_bit U
    rw [ad_mat_mul_int_vec_commutes_ring_hom]
    exact lie_algebra_galois_descent.2 fun φ => span_rational_characterization.1 k (φ.comp i.toRatAlgHom.toLinearMap)
variable {R}
theorem factorization_under_powered_representation (log : p_adic_log_spectrum_bound) {a} (h : auxiliary_structure_hypotheses_transcendence_flatness_framework D.L (R.ϱ l σ) a) {m : ℕ} (o : 0 < m) :
    ∃ (a' : _) (q : ℚ_[l]), q ≠ 0 ∧ auxiliary_structure_hypotheses_transcendence_flatness_framework D.L (R.ϱ l (σ ^ m)) a' ∧ a = q • a' := by
  obtain ⟨a', p⟩ := (log _ _ l _ ⟨_, D.mem⟩ (preserves_mem R l (σ ^ m))).1
  obtain ⟨q, q0, e⟩ := ((log _ _ l _ ⟨_, D.mem⟩ (preserves_mem R l σ)).2 a' (sub_measure_pow_scaling (map_pow (R.ϱ l) σ m ▸ p) o)).2.1 a h
  exact ⟨a', q, Rat.cast_ne_zero.2 q0.ne', p, e⟩
theorem eval2_U_j_scaling (centralizer_idempotent_decomp : centralizer_and_idempotent_decomposition) (e : unit_coefficient_in_valuation_ring D ε) {ω} (h : ω ∈ almost_complex_lattice_automorphic.W.commutant_of_lie_element D) : ∃ z : ℂ, z • ε = ε * map_ofReal_formula ω := by
  obtain ⟨s, a, -, b, c⟩ := (centralizer_idempotent_decomp D).2
  refine Submodule.mem_span_singleton.1 (Submodule.span_le (p := (Submodule.span ℂ {ε}).comap (LinearMap.mulLeft ℂ ε)).2
    (fun ε' m => Submodule.mem_span_singleton.2 ?_) (b.ge (Submodule.subset_span ⟨ω, h, rfl⟩)))
  obtain rfl | d := eq_or_ne ε ε'
  exacts [⟨1, (one_smul _ _).trans e.1.symm⟩, ⟨0, (zero_smul _ _).trans ((c ε ((a ε).2 e)).2 ε' m d).symm⟩]
theorem spectrum_bound_for_perturbed_ad (max_bound_bounded_arithmetic_instances_3_2 : spectrum_cardinality_limit_preservation_lie_adjugation_intertwining) (log : p_adic_log_spectrum_bound) (centralizer_idempotent_decomp : centralizer_and_idempotent_decomposition) (v : transcendental_witness l) (e : unit_coefficient_in_valuation_ring D ε) {m} (h : ∀ τ ∈ K R (l ^ 2), approx_norm v.κ ε (R.ϱ l τ) ≤ m)
    {U} (r : ∀ x ∈ U, (fun i => (x i : ℚ_[l])) ∈ p_adic_span_submodule l C k y) {a} (p : auxiliary_structure_hypotheses_transcendence_flatness_framework D.L (R.ϱ l σ) a) :
    ∀ b ∈ cons_bit (closure_transfer_across_spans D U), matrix_spectrum_cardinality (ε * ad D.L ℂ (v.κ ∘ a + b)) ≤ m := fun b q => by
  obtain ⟨T, hT⟩ : ∃ T : is_symplectic_form D.n ℂ, ∀ b, b ∈ T ↔ ε * ad D.L ℂ b ∈ Submodule.span ℂ {A | ∃ g ∈ (K R (l ^ 2)).toSubmonoid.map (R.ϱ l),
      ∃ a, auxiliary_structure_hypotheses_transcendence_flatness_framework D.L g a ∧ A = ε * ad D.L ℂ (v.κ ∘ a)} :=
    ⟨Submodule.comap (LinearMap.mulLeft ℂ ε ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D.L ℂ) _, fun _ => Submodule.mem_comap⟩
  have submatrix_2 : ∀ (c : ℚ_[l]) (x : vec_2 D.n ℚ_[l]), v.κ ∘ (c • x) = v.κ c • v.κ ∘ x := fun c x => funext fun _ => map_mul _ _ _
  have t1 : ∀ σ a, auxiliary_structure_hypotheses_transcendence_flatness_framework D.L (R.ϱ l σ) a → v.κ ∘ a ∈ T := fun σ a p => by
    obtain ⟨j, o, -, w⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (K_R_index_bound R (pow_pos (Fact.out : l.Prime).pos 2)).1 σ
    obtain ⟨a', q, -, p', e'⟩ := factorization_under_powered_representation log p o
    rw [e', submatrix_2]
    exact T.smul_mem _ ((hT _).2 (Submodule.subset_span ⟨_, ⟨_, w, rfl⟩, a', p', rfl⟩))
  have t2 : ∀ ω ∈ almost_complex_lattice_automorphic.W.commutant_of_lie_element D, ∀ b ∈ T, map_ofReal_formula ω *ᵥ b ∈ T := fun ω c b m => by
    obtain ⟨z, f⟩ := eval2_U_j_scaling centralizer_idempotent_decomp e c
    rw [hT, central_element_scales_ad (z := map_ofReal_formula ω) (derivation_extension_composed (Rat.castHom ℂ) c), ← mul_assoc, ← f, smul_mul_assoc]
    exact Submodule.smul_mem _ z ((hT b).1 m)
  have sum_bounded_by_next_growth : ∀ x ∈ p_adic_span_submodule l C k y, v.κ ∘ x ∈ T := fun x m => by
    induction m using Submodule.span_induction with
    | mem x m =>
      obtain ⟨ω, c, u, g, a, ⟨τ, f, w⟩, s, p, rfl⟩ := m
      rw [weight_decomposition_proximity.padic_centralizer_bound.matrix_vec_mul_map_commutes, rational_matrix_embedding_compatibility]
      exact t2 ω c _ (t1 ⟨τ, fixing_subgroup_membership.2 f⟩ a (by rwa [← tendsto_nhds_unique s (ultralimit R (σ := ⟨τ, fixing_subgroup_membership.2 f⟩) w)]))
    | zero => rw [show v.κ ∘ (0 : vec_2 D.n _) = 0 from funext fun _ => map_zero v.κ]; exact T.zero_mem
    | add x z _ _ p q => rw [show v.κ ∘ (x + z) = v.κ ∘ x + v.κ ∘ z from funext fun _ => map_add v.κ _ _]; exact T.add_mem p q
    | smul c x _ p => rw [submatrix_2]; exact T.smul_mem _ p
  have opaque_implication_3 : closure_transfer_across_spans D U ≤ (T.restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℂ).compLeft _) := Submodule.span_le.2 (by
    rintro _ ⟨ω, c, x, m, rfl⟩
    change Rat.castHom ℂ ∘ _ ∈ T
    rw [weight_decomposition_proximity.padic_centralizer_bound.matrix_vec_mul_map_commutes, show Rat.castHom ℂ ∘ x = v.κ ∘ (fun i => (x i : ℚ_[l])) from funext fun _ => (map_ratCast v.κ _).symm]
    exact t2 ω c _ (sum_bounded_by_next_growth _ (r x m)))
  exact spectrum_bound_via_idempotent_submonoid max_bound_bounded_arithmetic_instances_3_2 D.L v.κ v.nm e.1 _ (by rintro _ ⟨g, w, rfl⟩; exact ⟨commute_epsilon_rho_map v.κ log w e, h g w⟩) _
    ((hT _).1 (T.add_mem (t1 σ a p) (Submodule.span_le.2 (by rintro _ ⟨x, m, rfl⟩; exact opaque_implication_3 m) q)))
end
variable {S : zeta_measure_structure}
theorem hypothesis_extension_implies_conclusion (field_descent_valuation_3 : F.field_descent_valuation) (max_bound_bounded_arithmetic_instances_3_2 : spectrum_cardinality_limit_preservation_lie_adjugation_intertwining) (twisted_coeval_term : gaussian_lipschitz_bound) (log : p_adic_log_spectrum_bound) (centralizer_idempotent_decomp : centralizer_and_idempotent_decomposition) (existence_of_l_adic_element_result : existence_of_l_adic_element) (auxiliary_implication_spectral_bounds_and_nilpotency : bounded_denominator_for_algebraic_element) (bounded_search_existence : refinement_existence) (lifting_with_ring_hom : separable_element_valuation_bound_valuation_integrality_spectral)
    (inv_fun_decode_roundtrip : Ext S → height_comparison_inequality_valuation_integrality_spectral S) : ext_implies_p_adic_membership_gives_bounded_conductor S := fun x rk D U₀ s => by
  obtain ⟨r₀, _, r2, tower_one_lower_bound⟩ := x.span_of_algebra_map_image.1 D U₀ s
  obtain ⟨c, c', ζ, c0, az, span_of_algebra_map_image⟩ := x.span_of_algebra_map_image.2.1 D (square_root_field_closure_result s) r₀ r2
  obtain ⟨c₁, h_mu_property⟩ := x.ar.2.2.2.1 D
  obtain ⟨c₂, id⟩ := auxiliary_implication_spectral_bounds_and_nilpotency D
  refine ⟨c₁ + (c' + 3).factorial + 1 + (c' + c' + 1 + 1 + 1) * c₂, r₀, ζ, by omega, az, fun y hy k η R hi hh hz => ?_⟩
  obtain ⟨r, height_zero_real, r1, h_mu_property⟩ := h_mu_property y k η hi hh
  have c0_prime_bound : (2 : ℝ) ≤ finrank ℚ k + η + 2 := by have := hh.1; simp; positivity
  refine ⟨r * (c' + 3).factorial, by positivity, ?_, fun p w σ i k_leq_R_bound block_matrix_assembly card_le_two_pow_T m top => ?_⟩
  · rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    exact (big_O_add c0_prime_bound r1 ((Real.log_le_self (by positivity)).trans (nat_cast_le_X_pow c0_prime_bound _))).trans (pow_le_pow_right₀ (by linarith) (Nat.le_add_right _ _))
  have two_pow_le_ack_three := factorial_divisibility_implies_bound w card_le_two_pow_T (dvd_mul_left _ _)
  obtain ⟨γ, mk⟩ := R.ex σ
  obtain ⟨E, f, z, ω, 𝔱, δ₀, δ, span_of_algebra_map_image, -, ce, -⟩ := span_of_algebra_map_image p w y γ k_leq_R_bound (tower_one_lower_bound y hi.1 hy) ((K_R_membership_criterion (R := R) (by omega) mk).1 m) (by omega)
    (block_matrix_assembly ▸ fixing_subgroup_membership.1 σ.2 _ hz) (h_mu_property p w (mt (·.mul_right _) card_le_two_pow_T) (block_matrix_assembly ▸ fixing_subgroup_membership.1 σ.2)) (block_matrix_assembly ▸ mk)
  obtain ⟨θ, e1, e2, g_inverse_lipschitz, ⟨N, n1, j, shift_two⟩, N', degree_triple, square_cubic_bound, triple_product_cubic_bound⟩ := ce x.ar.1
  obtain ⟨f_i_nonzero, -, d1, d2, ⟨_, -, d3⟩, -⟩ := span_of_algebra_map_image.frob
  have frobenius_lift_degree_bound_result : map_to_real_x δ *ᵥ z = z := real_span_le_iff (W := (map_to_real_x δ).mulVecLin.eqLocus .id).2 (fun a h => (coe_matrix_vecMul_commute δ a).trans (congrArg int_to_rat_coe (d2 a h))) span_of_algebra_map_image.tor.1.2.2
  obtain ⟨sep, d, d0, dl, id⟩ := id z span_of_algebra_map_image.tor.1.1 θ N N' (p ^ j) g_inverse_lipschitz.1 (Algebra.commute_of_mem_adjoin_singleton_of_commute
    (adjoin_map_mem_subalgebra (Rat.castHom ℝ) e1) ((ad_intertwining_map (Rat.castHom ℝ) d1.1 z).trans (congrArg (ad D.L ℝ · * _) frobenius_lift_degree_bound_result)).symm).eq.symm
    (fun ω h => (Algebra.commute_of_mem_adjoin_singleton_of_commute e1 ((centralizer_idempotent_decomp D).1 𝔱 δ (Submodule.ext fun b =>
      mem_iff_ad_zero.trans (span_of_algebra_map_image.tor.2.1 b).symm) ⟨(isUnit_iff_isUnit_det _).2 d3.2.1.isUnit, d1.1⟩ d2 ω h).symm).eq.symm) shift_two square_cubic_bound triple_product_cubic_bound
  have t := existence_of_l_adic_element_result D _ k y R _ p w r₀ γ c E f z ω 𝔱 δ₀ δ (by omega) mk span_of_algebra_map_image
  obtain ⟨W', -, W_Ex_zero_if_EE_eigen, h_val_eq_max, extended_weight_root_height_bounds_3, -⟩ := t 3 (by omega)
  refine ⟨d, (dl.trans ?_).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _)), d0, fun l _ v a o theta_log_map => ?_⟩
  · have p2 : (2 : ℝ) ≤ p := by exact_mod_cast (by omega : 2 ≤ p)
    exact_mod_cast big_O_pow (big_O_add p2 (big_O_add p2 (show (N : ℝ) ≤ p ^ c' by exact_mod_cast n1) (show (N' : ℝ) ≤ p ^ c' by exact_mod_cast degree_triple))
      (p2.trans_eq (pow_one _).symm)) c₂
  obtain ⟨W, -, w_of_EE_identity, w_of_WEx_identity, W_cubed_zero, -⟩ := t l o
  have u := w_of_EE_identity.1.1.map v.κ.mapMatrix
  obtain ⟨A, a1, a2⟩ : ∃ A ∈ Algebra.adjoin ℂ {map_ofReal_formula θ}, SemiconjBy (W.map v.κ) A (ad D.L ℂ (v.κ ∘ a)) := by
    obtain ⟨a, q, -, log_cubed_bound, rfl⟩ := factorization_under_powered_representation log theta_log_map (mul_pos c0 f_i_nonzero)
    rw [← map_ad_map, ad_smul_linear_bilinear_symplectic_bounds]
    refine semiconjby_adjoin_extension ?_ _ (adjoin_map_mem_subalgebra v.κ (Subalgebra.smul_mem _ ((log _ _ l _ ⟨_, D.mem⟩ (preserves_mem R l _)).2 a log_cubed_bound).1 q))
    rintro _ rfl
    refine ⟨map_ofReal_formula δ ^ f, pow_mem (adjoin_map_mem_subalgebra (Rat.castHom ℂ) e2) f, ?_⟩
    rw [← rational_matrix_embedding_compatibility v.κ, ← Matrix.map_pow, map_pow]
    exact SemiconjBy.map W_cubed_zero v.κ.mapMatrix
  refine ⟨fun π m e => ?_, fun U ex => lifting_with_ring_hom D U y _ (bounded_search_existence D U y ex.1).1 (generalized_eigenspace_commutation.2 (Submodule.span_mono (Set.image_mono (lip_value_monotonicity field_descent_valuation_3 ex.1 ex.2.1))
    (generalized_eigenspace_commutation.1 (mem_ad_stabilizer_iff.2 (adjoin_element_preserves_invariant_subspace (valuation_comap_le (abs_bound R mk) (x.span_of_algebra_map_image.2.2.2.2.1 D σ y γ _ mk (projection_satisfies_relation hi.1)) v.κ) (map_ad_map v.κ a ▸ adjoin_map_mem_subalgebra v.κ
      ((log _ _ l _ ⟨_, D.mem⟩ (preserves_mem R l σ)).2 a theta_log_map).1)))))) (minpoly_separable_under_semiconjugacy (sep.map (f := Rat.castHom ℂ)) ((aeval_map_ring_homomorphism (Rat.castHom ℂ) θ _).symm.trans
        (by rw [minpoly.aeval]; simp)) a1 u a2) fun ε e b q => (spectrum_bound_for_perturbed_ad max_bound_bounded_arithmetic_instances_3_2 log centralizer_idempotent_decomp v e (fun τ => inv_fun_decode_roundtrip x D U₀ s y hy k η R i σ hi hh top l v ε τ e)
          (rk D y k U hi ex l) theta_log_map b q).trans ?_⟩
  · obtain ⟨π', m', e'⟩ := semiconjby_adjoin_extension (W := W.map v.κ) (𝒜 := integrality_transfer_through_injective_map D (map_ofReal_formula θ)) (by
      rintro _ (rfl | ⟨ω, h, rfl⟩)
      exacts [⟨A, Algebra.adjoin_mono (by simp) a1, a2⟩, ⟨_, Algebra.subset_adjoin (.inr ⟨ω, h, rfl⟩), (commute_w_map v.κ w_of_WEx_identity ω h).symm⟩]) π m
    have := (lifting_condition_integrality_embedding_bounded.mul (A := W.map v.κ) (fun a b => (v.nm _).trans_le (w_of_EE_identity.2.1 a b)) (id v.toVal (by
      rw [← map_natCast v.κ, v.nm]; exact Padic.norm_natCast_eq_one_iff.2 (((Nat.coprime_primes Fact.out w.hp.1).2 o).pow_right j)) π' m'
      (u.mul_left_cancel ((e'.mul_right e').eq.trans (by rw [e]; exact e'.eq.symm)))) one_pos.le one_pos.le).mul (B := W⁻¹.map v.κ)
      (fun a b => (v.nm _).trans_le (w_of_EE_identity.2.2 a b)) (by positivity) one_pos.le
    rwa [mul_one, mul_one, mul_smul_comm, e'.eq, smul_mul_assoc, mul_assoc, ← Matrix.map_mul,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 w_of_EE_identity.1.1), Matrix.map_one _ (map_zero _) (map_one _), mul_one] at this
  obtain ⟨m, o, -, h⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (K_R_index_bound R (pow_pos (Fact.out : l.Prime).pos 2)).1 (σ ^ (c * f))
  have o' := mul_pos (mul_pos c0 f_i_nonzero) o
  rw [← pow_mul] at h
  rw [← rho_power_invariance i twisted_coeval_term log (show σ ∈ K R (3 ^ 2) from top.1) e o', rho_power_evaluation_formula i centralizer_idempotent_decomp W_Ex_zero_if_EE_eigen h_val_eq_max extended_weight_root_height_bounds_3 e, ← rho_power_evaluation_formula v.κ centralizer_idempotent_decomp w_of_EE_identity w_of_WEx_identity W_cubed_zero e]
  obtain ⟨a', q, q0, log_cubed_bound, e'⟩ := factorization_under_powered_representation log theta_log_map o'
  refine spectrum_bound_via_adjoint D.mem (map_ad_map v.κ a ▸ adjoin_map_mem_subalgebra v.κ (Algebra.adjoin_le ?_ (rho_l_sigma_in_adjoin log h log_cubed_bound))) (ad_intertwining_map _ (preserves_mem R l _).1.2)
    ((preserves_mem R l _).1.1.map v.κ.mapMatrix) e.1 (e.2.1 _)
  rintro _ rfl
  rw [← (inv_smul_eq_iff₀ q0).2 e', ad_smul_linear_bilinear_symplectic_bounds]
  exact Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton _ _) _
end almost_complex_lattice_automorphic.valuation_integrality_spectral.B
