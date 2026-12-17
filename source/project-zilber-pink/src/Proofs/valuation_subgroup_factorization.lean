import Proofs.product_function_vanishing

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.galois_analytic_division_framework.B
open Matrix almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift.main_structure_graded_algebra_evaluation_complex MvPolynomial almost_complex_lattice_automorphic.measurable_bounded_measurable_bounded_integrability
open almost_complex_lattice_automorphic.existence_large_set (aeval_scaled_homogeneous_subring_filter_adjoin)
open almost_complex_lattice_automorphic.cell_lifting_data.T (inv_mem')
open matrix_degree_bounded (multiplier_structure transpose_2 map_int_to_rat le_pow_base_bound transcendental_witness matrix_inverse_data has_good_index shift_le_out multiplicative_submultiplicative tower_10_pow_100)
variable {T : structure_equiv_lift} {D D' : data_bundle_almost_complex_lattice_automorphic} {o : arithmetic_data_structure_arithmetic_galois_representation_data T D} {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {C : D'.galois_descent_data_approximation_admissibility} {m : T.main_structure_graded_algebra_evaluation_complex} {x x' : T.X}
  {γ : gl_int D'.n} {d M N a j p w : ℕ} {A : Subgroup T.G} {κ : Type} {v : transcendental_witness p} {i : Fin (C.r 3)} {y y' : vec_2 D'.n ℝ} {F : vec_2 D'.n ℝ → ℂ}

theorem p_adic_val {R : Type} (S : Type) [CommRing R] [CommRing S] [Algebra R S] [Algebra R ℂ] [Algebra S ℂ] [IsScalarTower R S ℂ] [Finite κ]
    {P : MvPolynomial (Fin a → κ) R} (h : P.IsHomogeneous j) : ∃ Q : MvPolynomial κ S, Q.IsHomogeneous (a * j) ∧
      ∀ (θ : κ → ℂ) s ξ, (∀ I, ξ I = s * ∏ l, θ (I l)) → aeval ξ P = aeval θ Q * s ^ j :=
  ⟨_, h.aeval _ (hasDerivAt_product_scaled S), fun θ s ξ e => by
    rw [show ξ = _ from _root_.funext fun I => (e I).trans (mul_comm _ _), aeval_scaled_homogeneous_subring_filter_adjoin h]
    exact congrArg (· * _) (((comp_aeval_apply _ ((aeval θ).restrictScalars R) P).trans (by simp)).symm)⟩
theorem mem_divisor_set_membership (k : γ ∈ D'.tag_of (N * p ^ j)) : γ ∈ tower_10_pow_100 v D' N j := ⟨transfer_structure_congruence.set_antitone_in_M (Dvd.intro _ rfl) k, fun ξ q _ i => by
  choose c e using unit_in_set_implies_coprime k i
  refine ⟨∑ l, ((N * c l : ℤ) : ℂ) * ξ l, sum_mem fun l _ => mul_mem (intCast_mem v.V _) (q l), ?_⟩
  rw [Finset.mul_sum, mulVec, dotProduct]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [show le_pow_base_bound (map_int_to_rat γ.1 - 1) i l = (γ.1 - 1) i l by by_cases z : i = l <;> simp [z], e]; push_cast; ring⟩
theorem fiber_shift_formula {i'} (c : matrix_inverse_data v C i' y) (u : v.V.valuation (C.θ 3 y i / C.θ 3 y i') = 1) : matrix_inverse_data v C i y := by
  have e := fun l => (div_div_div_cancel_right₀ c.2.1 (C.θ 3 y l) (C.θ 3 y i)).symm.trans (div_eq_mul_inv _ _)
  exact ⟨c.1, (div_ne_zero_iff.1 (unit_val_ne_zero u)).1, fun l => e l ▸ mul_mem (c.2.2.1 l) (inv_mem' _ u.not_lt), c.2.2.2.imp fun _ =>
    And.imp_right fun q l r => by rw [e, map_mul, map_inv₀, q l r, u, inv_one, one_mul]⟩
theorem inv_closed_in (p0 : 0 < N) (t : 3 ∣ N) (extract_witness_from_existential_bounded_field_degree_framework : shift_le_out v C N i F) (k : γ ∈ D'.tag_of N) (q : y ∈ D'.X) (n : C.θ 3 y i ≠ 0) : F (multiplicative_action_instance γ y) = F y := by
  have q' : multiplicative_action_instance γ y ∈ D'.X := hom_group_action_equiv γ y ▸ (set_member_has_divisor k).choose_spec.2.1.2 y q
  obtain ⟨s, s0, e⟩ := ((C.base N p0 t).1.sep y q _ q').2 ⟨γ, k, rfl⟩
  obtain ⟨r, height_zero_real, e'⟩ := ((C.base 3 three_pos dvd_rfl).1.sep y q _ q').2 ⟨γ, transfer_structure_congruence.set_antitone_in_M t k, rfl⟩
  obtain ⟨l, P, Q, a, b, c, f⟩ := extract_witness_from_existential_bounded_field_degree_framework.2 y q n
  have := f _ q' (by simp [e', height_zero_real, n])
  rw [e, show s • C.θ N y = _ from _root_.funext fun _ => mul_comm _ _, ← aeval_eq_eval, aeval_scaled_homogeneous_subring_filter_adjoin a, aeval_scaled_homogeneous_subring_filter_adjoin b, aeval_eq_eval, ← f y q n,
    ← mul_assoc] at this
  exact mul_right_cancel₀ c (mul_right_cancel₀ (pow_ne_zero _ s0) this)
variable (o α)
theorem exists_subgroup_for_N (N) : ∃ A, filtration_pair o α N A := ⟨⟨⟨⟨{g | ∃ γ ∈ D'.tag_of N, α * o.mat g = map_int_to_rat γ.1 * α}, fun ⟨_, a, b⟩ ⟨_, c, d⟩ =>
  ⟨_, mul_mem a c, conjugacy_mul_product b d⟩⟩, 1, one_mem _, identity_matrix_represents_ad_one⟩, fun ⟨_, a, b⟩ => ⟨_, inv_mem a, conjugacy_inverse b⟩⟩, fun _ => Iff.rfl⟩
def subgroup_matrix_condition (S : Set (gl_int D'.n)) (A : Subgroup T.G) : Prop := ∀ g, g ∈ A ↔ ∃ γ ∈ S, α * o.mat g = map_int_to_rat γ.1 * α
variable (C)
def section_retraction_structure : Prop := ∀ N A, 0 < N → 3 ∣ N → filtration_pair o α N A → ∃ (a w : ℕ) (b : (Fin (a + 1) → Fin (C.r N)) → T.R),
  (∀ I, T.cyclic_vector_property_cartan_subalgebra_spectral (w + 1) (b I) ∧ b I ∈ T.span_implies A) ∧ (∀ x, is_product_function (fun I => T.ev x (b I)) (C.θ N (scaled_y0 o α x))) ∧
    ∀ j, ∀ f ∈ T.span_implies A, T.cyclic_vector_property_cartan_subalgebra_spectral ((w + 1) * j) f → ∃ P : MvPolynomial _ algebraic_closure_Q_in_C, P.IsHomogeneous j ∧ f = aeval b P
structure main_structure_valuation_subgroup_factorization (m : T.main_structure_graded_algebra_evaluation_complex) (v : transcendental_witness p) (w : ℕ) (b : (Fin (a + 1) → Fin (C.r 3)) → T.R) : Prop where
  hk : ∃ d, multiplier_structure D D' d α
  coefficient_true_branch : section_retraction_structure o α C
  h_mu_property : derivations_valuations_frobenius.hypothesis_structure_nonzero_weights m v.V p
  dg : ∀ I, T.cyclic_vector_property_cartan_subalgebra_spectral (w + 1) (b I) ∧ b I ∈ m.A v.V ⊤
  vr : ∀ x, is_product_function (fun I => T.ev x (b I)) (C.θ 3 (scaled_y0 o α x))
  un : ∀ x, m.triplet_structure v.V x → ∃ I, v.V.valuation (T.ev x (b I)) = 1
  pair_relation_preserves_integrality : ∀ x, (∃ t : ℂˣ, m.triplet_structure v.V (t • x)) ↔ has_good_index v C (scaled_y0 o α x)
variable {o α C}
theorem subgroup_implies_matrix_condition (l : filtration_pair o α N A) : subgroup_matrix_condition o α (tower_10_pow_100 v D' N 0) A := fun g =>
  (l g).trans (exists_congr fun _ => and_congr_left' ⟨fun k => mem_divisor_set_membership (by rwa [pow_zero, mul_one]), And.left⟩)
section
variable (h : multiplier_structure D D' d α) (p0 : 0 < M) (t0 : 3 ∣ M) (is : Is o α C M m)
include h p0 t0 is
theorem ev_nonzero_from_zeta (coefficient_true_branch : morphism_transfer_property) : section_retraction_structure o α C := fun N A p t l => by
  obtain ⟨w, wt⟩ := (C.base N p t).1.full
  have := coefficient_true_branch T D D' o α C M m N w ⟨d, h⟩ p0 t0 is p t wt A l
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_one.2 wt.1
  obtain ⟨a, e⟩ := Nat.exists_eq_add_one.2 T.kpos
  rw [e] at this
  obtain ⟨b, s, q, r⟩ := this
  obtain ⟨l, -⟩ := Function.ne_iff.1 ((C.base N p t).1.model.ne _ matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V)
  exact ⟨a, w, b, fun I => ⟨(q I).1, (q I).2.1⟩, fun x => ⟨s x, ((q fun _ => l).2.2 x).1, fun I => ((q I).2.2 x).2⟩, r⟩
theorem scalar_multiple_iff_theta_condition (V : ValuationSubring ℂ) (x : T.X) : (∃ t : ℂˣ, m.triplet_structure V (t • x)) ↔ ∃ j, scaled_y0 o α x ∈ D'.X ∧ C.θ M (scaled_y0 o α x) j ≠ 0 ∧
    (∀ l, C.θ M (scaled_y0 o α x) l / C.θ M (scaled_y0 o α x) j ∈ V) ∧ ∃ A ∈ C.𝒯 M, ∀ l ∈ A, V.valuation (C.θ M (scaled_y0 o α x) l / C.θ M (scaled_y0 o α x) j) = 1 := by
  classical
  obtain ⟨a, e, v, cd, ch⟩ := is.deriv_coefficient_vanishing
  refine ⟨fun ⟨t, k⟩ => ?_, fun ⟨j, _, n, u, A, k, b⟩ => ?_⟩
  · rw [← homogeneous_in_weights t x]
    obtain ⟨j, n, u⟩ := exists_index_with_bounded_ratios V.valuation.toMonoidWithZeroHom ((C.base M p0 t0).1.model.ne _ (properties_conjunction (o := o) h (t • x)))
    obtain ⟨c, q, r⟩ := (membership_char_equivalence.1 k).2
    have u' := fun l => (V.valuation_le_one_iff _).1 (u l)
    refine ⟨j, properties_conjunction h _, n, u', ((ch c).1 q).2.imp fun A => And.imp_right fun s l z => ?_⟩
    obtain ⟨i, s, l, rfl⟩ := s l z
    have := (ev_product_implies_relation (v _)).eq n (e i)
    rw [e.symm_apply_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ l)] at this
    exact (product_valuation_one_factors (u' _) (prod_mem fun _ _ => u' _) (product_valuation_one_factors (k.1 _) (mul_mem (u' _) (prod_mem fun _ _ => u' _)) (this ▸ r i s)).2).1
  · have n' := ((ev_product_implies_relation (v x)).spectrum_ncard j).2 n
    have z : ∀ I, T.ev ((Units.mk0 _ n')⁻¹ • x) (m.z (e.symm I)) = ∏ l, C.θ M (scaled_y0 o α x) (I l) / C.θ M (scaled_y0 o α x) j := fun I => by
      rw [ev_smul_eq_mul_valuation_integral_closure_galois, (ev_product_implies_relation (v x)).eq n I, Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_cancel_left₀ n']; rfl
    refine ⟨_, membership_char_equivalence.2 ⟨e.symm.surjective.forall.2 fun I => z I ▸ prod_mem fun _ _ => u _, ∑ l ∈ A, .single (e.symm fun _ => l) 1 +
      .single (e.symm fun _ => j) (m.e - A.card), (ch _).2 ⟨by simp [cd A k, -Finsupp.single_tsub], A, k, fun l q =>
        ⟨e.symm fun _ => l, Finsupp.mem_support_iff.2 fun z => ?_, 0, by simp⟩⟩, fun i s => ?_⟩⟩
    · rw [Finsupp.add_apply, Finsupp.finset_sum_apply, add_eq_zero, Finset.sum_eq_zero_iff] at z
      simpa using z.1 l q
    · rcases Finset.mem_union.1 (Finsupp.support_add s) with s | s
      · obtain ⟨l, q, s⟩ := Finsupp.mem_support_finset_sum _ s
        rw [Finset.mem_singleton.1 (Finsupp.support_single_subset s), z, map_prod]
        exact Finset.prod_eq_one fun _ _ => b l q
      · simp [Finset.mem_singleton.1 (Finsupp.support_single_subset s), z, n]
end
theorem main_existence_theorem_valuation_subgroup_factorization (coefficient_true_branch : morphism_transfer_property) (h : multiplier_structure D D' d α) (is : Is o α C 3 m) : ∃ (a : ℕ) (e : m.κ ≃ (Fin (a + 1) → _)), ∀ p (v : transcendental_witness p), derivations_valuations_frobenius.hypothesis_structure_nonzero_weights m v.V p →
    main_structure_valuation_subgroup_factorization o α C m v 0 fun I => m.z (e.symm I) :=
  let ⟨a, e, q, _⟩ := is.deriv_coefficient_vanishing
  ⟨a, e, fun _ v h_mu_property => ⟨⟨d, h⟩, ev_nonzero_from_zeta h three_pos dvd_rfl is coefficient_true_branch, h_mu_property, fun _ => ⟨m.integer_matrix_one _, m.z_in_A_V_K _ _⟩, fun x => ev_product_implies_relation (q x),
    fun _ k => e.symm.surjective.exists.1 (exists_unit_valuation_basis_element k), scalar_multiple_iff_theta_condition h three_pos dvd_rfl is v.V⟩⟩
namespace main_structure_valuation_subgroup_factorization
variable {b : (Fin (a + 1) → Fin (C.r 3)) → T.R} (c : main_structure_valuation_subgroup_factorization o α C m v w b)
include c
theorem valuation_of_basis_element_is_unit (k : m.triplet_structure v.V x) (q : matrix_inverse_data v C i (scaled_y0 o α x)) : v.V.valuation (T.ev x (b fun _ => i)) = 1 :=
  let ⟨I, u⟩ := c.un x k
  (product_valuation_one_factors (m.ev_preserves_valuation_on_integral_closure k.1 _ (c.dg _).2) (prod_mem fun _ _ => q.2.2.1 _) ((congrArg _ ((c.vr x).eq q.2.1 I)).symm.trans u)).1
theorem exists_approximation_at_index (k : m.triplet_structure v.V x) : ∃ i, matrix_inverse_data v C i (scaled_y0 o α x) := (c.pair_relation_preserves_integrality x).1 ⟨1, (one_smul ℂˣ x).symm ▸ k⟩
theorem pow_shift_and_scaling (k : m.triplet_structure v.V x) (u : v.V.valuation (T.ev x (b fun _ => i)) = 1) : matrix_inverse_data v C i (scaled_y0 o α x) := by
  obtain ⟨l, q⟩ := c.exists_approximation_at_index k
  have := (congrArg _ ((c.vr x).eq q.2.1 fun _ => i)).symm.trans u
  rw [map_mul, c.valuation_of_basis_element_is_unit k q, one_mul, Fin.prod_const, map_pow] at this
  exact fiber_shift_formula q ((pow_eq_one_iff_of_nonneg zero_le a.succ_ne_zero).1 this)
theorem surjectivity_of_evaluation_map (q : matrix_inverse_data v C i y) : ∃ x, scaled_y0 o α x = y ∧ m.triplet_structure v.V x :=
  let ⟨x, e⟩ := evaluation_surjective c.hk.choose_spec o q.1; let ⟨t, k⟩ := (c.pair_relation_preserves_integrality x).2 ⟨i, e ▸ q⟩
  ⟨_, (homogeneous_in_weights t x).trans e, k⟩
variable (p0 : 0 < N) (t0 : 3 ∣ N)
include p0 t0
theorem existence_of_interpolating_function_valuation_approximation_equivalences (l : filtration_pair o α N A) (le : A ≤ m.Γ) {f n} (k : f ∈ m.B v.V A) (dg : T.cyclic_vector_property_cartan_subalgebra_spectral ((w + 1) * n) f) :
    ∃ F, shift_le_out v C N i F ∧ ∀ x, F (scaled_y0 o α x) = T.ev x f / T.ev x (b fun _ => i) ^ n := by
  obtain ⟨d, h⟩ := c.hk
  have e := Function.FactorsThrough.extend_apply (f := scaled_y0 o α) (g := fun x => T.ev x f / T.ev x (b fun _ => i) ^ n) (fun x x' q => by
    obtain ⟨s, rfl⟩ := evaluation_fiber_scalar h q
    simp only [ev_homogeneous_scaling dg, ev_homogeneous_scaling (c.dg _).1, mul_pow, pow_mul]
    exact (mul_div_mul_left _ _ (pow_ne_zero _ (pow_ne_zero _ s.ne_zero))).symm) 0
  refine ⟨_, ⟨fun y q => ?_, fun y q z => ?_⟩, e⟩
  · obtain ⟨x, rfl, r⟩ := c.surjectivity_of_evaluation_map q
    rw [e, div_eq_mul_inv, ← inv_pow]
    exact mul_mem (ev_maps_into_valuation r.1 k) (pow_mem (inv_mem' _ (c.valuation_of_basis_element_is_unit r q).not_lt) n)
  obtain ⟨a', w', b', -, vr, fl⟩ := c.coefficient_true_branch N A p0 t0 l
  have u : b (fun _ => i) ∈ symplectic_structure A := (m.mem_B_iff_mem_Galois_and_integral.1 (m.integral_closure_top_le_B le (c.dg _).2)).1
  obtain ⟨P, i_two_ge_one, inv_gamma_mul_eq_one⟩ := fl ((w + 1) * n) _ ((symplectic_structure A).mul_mem (m.mem_B_iff_mem_Galois_and_integral.1 k).1 (pow_mem u (n * w'))) (by
    convert mul_reverses_order dg (trace_power_mul_index (c.dg _).1 _) using 1; ring)
  obtain ⟨Q, delta_x_expansion_sum, delta_eq_difference⟩ := fl ((w + 1) * n) _ (mul_mem (pow_mem u n) (pow_mem u (n * w'))) (by
    convert mul_reverses_order (trace_power_mul_index (c.dg _).1 _) (trace_power_mul_index (c.dg _).1 _) using 1; ring)
  obtain ⟨P', iterate_three_eq_compose, iterate_four_eq_compose⟩ := p_adic_val ℂ i_two_ge_one
  obtain ⟨Q', h_main_implication, commutator_prop_imp⟩ := p_adic_val ℂ delta_x_expansion_sum
  have : ∀ y ∈ D'.X, C.θ 3 y i ≠ 0 → eval (C.θ N y) Q' ≠ 0 ∧ _ * eval (C.θ N y) Q' = eval (C.θ N y) P' := fun y q z => by
    obtain ⟨x, rfl⟩ := evaluation_surjective h o q
    obtain ⟨s, s0, hs⟩ := vr x
    have n0 := pow_ne_zero n (((c.vr x).spectrum_ncard i).2 z)
    have choice_cubic_bound := iterate_four_eq_compose _ s _ hs
    have h_exponential_bound := commutator_prop_imp _ s _ hs
    rw [← comp_aeval_apply, aeval_eq_eval] at choice_cubic_bound h_exponential_bound
    rw [← inv_gamma_mul_eq_one, map_mul] at choice_cubic_bound
    rw [← delta_eq_difference, map_mul, map_pow] at h_exponential_bound
    refine ⟨left_ne_zero_of_mul (h_exponential_bound ▸ mul_ne_zero n0 (by rw [map_pow, pow_mul]; exact pow_ne_zero _ n0)),
      (congrArg (· * _) (e x)).trans (mul_right_cancel₀ (pow_ne_zero ((w + 1) * n) s0) ?_)⟩
    rw [mul_assoc, ← choice_cubic_bound, ← h_exponential_bound, ← mul_assoc, div_mul_cancel₀ _ n0]
  exact ⟨_, P', Q', iterate_three_eq_compose, h_main_implication, (this y q z).1, fun y q z => (this y q z).2⟩
theorem of_Over_pair (extract_witness_from_existential_bounded_field_degree_framework : shift_le_out v C N i F) {S} (l : subgroup_matrix_condition o α S A) (inv : ∀ γ ∈ S, ∀ y ∈ D'.X, C.θ 3 y i ≠ 0 → F (multiplicative_action_instance γ y) = F y) :
    bracket_structure m v.V A (b fun _ => i) fun x => F (scaled_y0 o α x) := by
  obtain ⟨d, h⟩ := c.hk
  obtain ⟨a', -, b', -, vr, -⟩ := c.coefficient_true_branch N _ p0 t0 (exists_subgroup_for_N o α N).choose_spec
  refine ⟨⟨(c.dg _).2, _, (c.dg _).1⟩, ⟨_, inferInstance, b', fun x z => ?_⟩, fun s x => by simp [homogeneous_in_weights], fun g k x z =>
    let ⟨γ, q, r⟩ := (l g).1 k; (congrArg F (equivariant_evaluation_under_action r x)).trans (inv γ q _ (properties_conjunction h x) (((c.vr x).spectrum_ncard i).1 z)),
    fun x k u => extract_witness_from_existential_bounded_field_degree_framework.1 _ (c.pow_shift_and_scaling k u)⟩
  obtain ⟨n, P, Q, i_two_ge_one, inv_gamma_mul_eq_one, iterate_three_eq_compose, iterate_four_eq_compose⟩ := extract_witness_from_existential_bounded_field_degree_framework.2 _ (properties_conjunction h x) (((c.vr x).spectrum_ncard i).1 z)
  obtain ⟨l, p_adic_prime_nonzero⟩ := Function.ne_iff.1 ((C.base N p0 t0).1.model.ne _ (properties_conjunction (o := o) h x))
  choose s s0 hs using vr
  have e : ∀ x, ∀ P : MvPolynomial _ ℂ, P.IsHomogeneous n → aeval (fun I => T.ev x (b' I)) (rename (Fin.cons · fun _ => l) P) =
      eval (C.θ N (scaled_y0 o α x)) P * (s x * C.θ N (scaled_y0 o α x) l ^ a') ^ n := fun x P k => by
    rw [aeval_rename, ← aeval_eq_eval, ← aeval_scaled_homogeneous_subring_filter_adjoin k]
    exact congrArg (aeval · P) (_root_.funext fun j => (hs x _).trans (by simp [Fin.prod_univ_succ, mul_left_comm]))
  exact ⟨_, _, (e x Q inv_gamma_mul_eq_one).trans_ne (mul_ne_zero iterate_three_eq_compose (pow_ne_zero _ (mul_ne_zero (s0 x) (pow_ne_zero _ p_adic_prime_nonzero)))), fun x z =>
    Eq.trans (by rw [e x Q inv_gamma_mul_eq_one, ← mul_assoc, iterate_four_eq_compose _ (properties_conjunction h x) (((c.vr x).spectrum_ncard i).1 z)]) (e x P i_two_ge_one).symm⟩
variable (valuation_integral_condition_unconditional : valuation_integral_condition) (l : subgroup_matrix_condition o α (tower_10_pow_100 v D' N j) A) (le : A ≤ m.Γ) (etale_and_subring : m.frame_structure_pade_approximation_main v.V A)
include l
omit t0 in
theorem sub_2 : 0 < N * p ^ j ∧ A ∈ T.Op ∧ ∃ B ≤ A, filtration_pair o α (N * p ^ j) B :=
  let ⟨B, q⟩ := exists_subgroup_for_N o α (N * p ^ j)
  have z := Nat.mul_pos p0 (pow_pos c.h_mu_property.1.pos j)
  have s : B ≤ A := fun g k => (l g).2 (((q g).1 k).imp fun _ => And.imp_left mem_divisor_set_membership)
  ⟨z, (T.up B (operator_membership_valuation_subgroup_factorization c.hk.choose_spec z q)).1 A s, B, s, q⟩
include le
theorem eqv_implies_congruent_mod (k : m.triplet_structure v.V x) (k' : m.triplet_structure v.V x') (q : multiplicative_submultiplicative v C N j (scaled_y0 o α x) (scaled_y0 o α x')) : ∃ s s' : ℂˣ, m.congruent_mod_n v.V A (s • x) (s' • x') := by
  obtain ⟨i, c1, c2, q⟩ := q
  obtain ⟨p1, -, B, s, lb⟩ := c.sub_2 p0 l
  have r : ∀ n, ∀ f ∈ m.B v.V A, T.cyclic_vector_property_cartan_subalgebra_spectral ((w + 1) * n) f →
      (T.ev x f / T.ev x (b fun _ => i) ^ n, T.ev x' f / T.ev x' (b fun _ => i) ^ n) ∈ algebraic_element v.V := fun n f t dg => by
    obtain ⟨F, extract_witness_from_existential_bounded_field_degree_framework, e⟩ := c.existence_of_interpolating_function_valuation_approximation_equivalences (i := i) p1 (t0.mul_right _) lb (s.trans le) (m.mem_B_iff_mem_Galois_and_integral.2 ⟨fun g a => (m.mem_B_iff_mem_Galois_and_integral.1 t).1 g (s a), (m.mem_B_iff_mem_Galois_and_integral.1 t).2⟩) dg
    rw [← e, ← e]
    refine ⟨extract_witness_from_existential_bounded_field_degree_framework.1 _ c1, extract_witness_from_existential_bounded_field_degree_framework.1 _ c2, q F extract_witness_from_existential_bounded_field_degree_framework fun γ a y z _ => ?_⟩
    obtain ⟨x, rfl⟩ := evaluation_surjective c.hk.choose_spec o z
    obtain ⟨g, r⟩ := lift c.hk.choose_spec o a.1
    rw [← equivariant_evaluation_under_action r, e, e, evaluation_group_action_invariant_valuation_subgroup_factorization (m.mem_B_iff_mem_Galois_and_integral.1 t).1 ((l g).2 ⟨γ, a, r⟩), evaluation_group_action_invariant_valuation_subgroup_factorization (m.integral_closure_K_mem_Galois (c.dg _).2) (le ((l g).2 ⟨γ, a, r⟩))]
  obtain ⟨n, u⟩ := exists_unit_valuation_basis_element k
  have z := m.integral_closure_top_le_B (V := v.V) le (m.z_in_A_V_K _ n)
  have g := r 1 _ (pow_mem z (w + 1)) (mul_comm 1 _ ▸ trace_power_mul_index (m.integer_matrix_one n) _)
  have u' : v.V.valuation (T.ev x' (m.z n)) = 1 := (pow_eq_one_iff_of_nonneg zero_le w.succ_ne_zero).1 (by
    simpa [c.valuation_of_basis_element_is_unit k' c2] using near_diagonal_valuation_transfer g (by simp [u, c.valuation_of_basis_element_is_unit k c1]))
  refine ⟨(Units.mk0 _ (unit_val_ne_zero u))⁻¹, (Units.mk0 _ (unit_val_ne_zero u'))⁻¹, equivalence_from_evaluation_pairwise (k.lift_mul_invariance (by simp [u])) (k'.lift_mul_invariance (by simp [u'])) fun e f t dg =>
    near_diagonal_division (show (_ ^ e, _ ^ e) ∈ _ from pow_mem g e) (by simp [u, c.valuation_of_basis_element_is_unit k c1]) ?_⟩
  have := unit_val_ne_zero u
  have := unit_val_ne_zero u'
  convert r e _ (mul_mem t (pow_mem z (w * e))) (by convert mul_reverses_order dg (trace_power_mul_index (m.integer_matrix_one n) _) using 1; ring) using 2 <;>
    simp only [ev_homogeneous_scaling dg, map_mul, map_pow, Units.val_inv_eq_inv_val, Units.val_mk0, pow_one, div_pow, inv_pow] <;> field_simp <;> ring
include valuation_integral_condition_unconditional etale_and_subring
theorem good_theta_instance (k : m.congruent_mod_n v.V A x x') : multiplicative_submultiplicative v C N j (scaled_y0 o α x) (scaled_y0 o α x') :=
  let ⟨i, q⟩ := c.exists_approximation_at_index k.1; let ⟨p1, op, _⟩ := c.sub_2 p0 l
  ⟨i, q, c.pow_shift_and_scaling k.2.1 (near_diagonal_valuation_transfer (ev_pair_in_near_diagonal k (m.integral_closure_top_le_B le (c.dg _).2)) (c.valuation_of_basis_element_is_unit k.1 q)), fun _ extract_witness_from_existential_bounded_field_degree_framework inv =>
    (equivalence_implies_F_pair_in_relation valuation_integral_condition_unconditional ⟨c.h_mu_property, op, le, etale_and_subring⟩ (c.of_Over_pair p1 (t0.mul_right _) extract_witness_from_existential_bounded_field_degree_framework l inv) k.1 (c.valuation_of_basis_element_is_unit k.1 q) k).2.2⟩
theorem approximation_iff_scalar_equivalence (x x') : multiplicative_submultiplicative v C N j (scaled_y0 o α x) (scaled_y0 o α x') ↔ ∃ s s' : ℂˣ, m.congruent_mod_n v.V A (s • x) (s' • x') := by
  refine ⟨fun q => ?_, fun ⟨s, s', k⟩ => homogeneous_in_weights s x ▸ homogeneous_in_weights s' x' ▸ c.good_theta_instance p0 t0 valuation_integral_condition_unconditional l le etale_and_subring k⟩
  obtain ⟨t, k⟩ := (c.pair_relation_preserves_integrality x).2 (q.imp fun _ => And.left)
  obtain ⟨t', k'⟩ := (c.pair_relation_preserves_integrality x').2 (q.imp fun _ r => r.2.1)
  obtain ⟨s, s', r⟩ := c.eqv_implies_congruent_mod p0 t0 l le k k' (by rwa [homogeneous_in_weights, homogeneous_in_weights])
  exact ⟨_, _, mul_smul s t x ▸ mul_smul s' t' x' ▸ r⟩
end main_structure_valuation_subgroup_factorization
theorem bound_le_gamma (l₀ : filtration_pair o α M m.Γ) (t : M ∣ N) (l : subgroup_matrix_condition o α (tower_10_pow_100 v D' N j) A) : A ≤ m.Γ := fun g k =>
  (l₀ g).2 (((l g).1 k).imp fun _ => And.imp_left fun q => transfer_structure_congruence.set_antitone_in_M t q.1)
theorem span_bilinear_closure (coefficient_true_branch : morphism_transfer_property) (valuation_integral_condition_unconditional : valuation_integral_condition) : valuation_equivalence_property := fun _ _ _ _ _ _ _ ⟨_, h⟩ is p v _ _ h_mu_property p0 t0 l etale_and_subring =>
  let ⟨_, _, c⟩ := main_existence_theorem_valuation_subgroup_factorization coefficient_true_branch h is
  (c p v h_mu_property).approximation_iff_scalar_equivalence p0 t0 valuation_integral_condition_unconditional (subgroup_implies_matrix_condition l) (bound_le_gamma is.tag_of t0 (subgroup_implies_matrix_condition (v := v) l)) etale_and_subring

end almost_complex_lattice_automorphic.galois_analytic_division_framework.B
