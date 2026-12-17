import Proofs.polynomial_lifting_valuation
import Proofs.valuation_integrality_conditions
import Proofs.bounded_matrix_irreducible_poly
import Proofs.bounded_poly_solvability
import Proofs.fibonacci_growth_bounds
import Proofs.integral_valuation_lift

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace fast_growing_bounds_algebraic.M.adjoin_coefficient_transfer
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift almost_complex_lattice_automorphic.arithmetic_galois_representation_data.e_base_sequence almost_complex_lattice_automorphic.existence_large_set almost_complex_lattice_automorphic.derivations_valuations_frobenius MvPolynomial Set Function Matrix tower_exp_and_integral_bounds
open Algebra (adjoin subset_adjoin adjoin_le)
open Fintype (card)
variable {T : structure_equiv_lift} (m : T.main_structure_graded_algebra_evaluation_complex) {V : ValuationSubring ℂ} {K : IntermediateField ℚ ℂ} {B b : ℕ}

theorem hom (t : Finset (m.κ →₀ ℕ)) (c : (m.κ →₀ ℕ) → algebraic_closure_Q_in_C) (n : ℕ) (h : ∑ d ∈ t, c d • d.prod (fun i n => m.z i ^ n) = 0) :
    ∑ d ∈ t with d.degree = n, c d • d.prod (fun i n => m.z i ^ n) = 0 := by
  have g : ∀ d : m.κ →₀ ℕ, T.cyclic_vector_property_cartan_subalgebra_spectral d.degree (d.prod fun i n => m.z i ^ n) := fun d s x => by
    have : ∀ i, T.ev (s • x) (m.z i) = s.1 ^ 1 * T.ev x (m.z i) := fun i => m.integer_matrix_one i s x
    simp only [Finsupp.prod, map_prod, map_pow, this, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, pow_one]
    rfl
  have := congrArg (fun f => (T.indicator_nnreal_module_map_teichmuller f).coeff n) h
  simp only [map_sum, map_smul, fun d => graded_map_of_graded_component (g d), Polynomial.finsetSum_coeff, Polynomial.coeff_smul,
    Polynomial.coeff_monomial, map_zero, Polynomial.coeff_zero, smul_ite, smul_zero] at this
  rwa [Finset.sum_filter]
theorem pair_action_identity : IsField (is_O_at_point ⊤ K) := ⟨exists_pair_ne _, mul_comm, fun {b} n => ⟨⟨b.1⁻¹, trivial, K.inv_mem b.2.2⟩,
  Subtype.ext (mul_inv_cancel₀ fun z => n (Subtype.ext z))⟩⟩
theorem relation_monotone_zero_level (h : transfer_structure_transfer_structure_and_integral_closure (is_O_at_point ⊤ K) m.z) (f : FiniteDimensional ℚ K) : m.filtration_submodule_set K := ⟨f, fun _ u => h.lift_equiv pair_action_identity fun f v => (vanishing_set_closure _ f).1 (u v)⟩
theorem extract_pl_or_u (a : algebraic_closure_Q_in_C) (u : a ∈ is_O_at_point ⊤ K) : a ∈ is_O_at_point V K ∨ a⁻¹ ∈ is_O_at_point V K :=
  (V.mem_or_inv_mem a).imp (fun h => ⟨h, u.2⟩) fun h => ⟨h, K.inv_mem u.2⟩
theorem apply_group_element_at_index (h : transfer_structure_transfer_structure_and_integral_closure (is_O_at_point ⊤ K) m.z) : ∃ S, LinearIndepOn algebraic_closure_Q_in_C id S ∧ ∀ K', K ≤ K' → ∀ f, f ∈ m.A V K' ↔ f ∈ Submodule.span (T.ring_hom_agreement_on_vanishing_elements V K') S :=
  (fderiv_re_eq_mul_re (O := is_O_at_point V ⊤) (fun a => extract_pl_or_u a ⟨trivial, trivial⟩) h pair_action_identity (hom m)).imp fun S u => ⟨u.1, fun K' l f =>
    (vanishing_set_closure _ f).trans ((u.2 (is_O_at_point V K') (fun _ a => ⟨a.1.1, l a.2.2⟩) f).trans (scaled_sum_in_span _ S f).symm)⟩
theorem basis_vector_as_linear_combination {r : ℕ} (π : Matrix (Fin r) m.κ ℤ) (a : Fin r) : (π.map (Int.cast : ℤ → T.R) *ᵥ m.z) a = ∑ i, π a i • m.z i :=
  Finset.sum_congr rfl fun _ _ => (zsmul_eq_mul _ _).symm
theorem linear_polynomial_coefficient {S : Type} [CommRing S] (a : S) (i : ℕ) :
    (Polynomial.X + Polynomial.C a).coeff (i + 1) = ((if i = 0 then 1 else 0 : ℤ) : S) := by
  rcases i <;> simp [Polynomial.coeff_X]
theorem negation_preserves_property {a : ℕ} (l : 1 ≤ a) {f f' : T.R} (p : multiplicative_submultiplicative m a f') (e : f + f' = 0) : bounded_moment_condition m a f := by
  refine ⟨Polynomial.X + Polynomial.C f', Polynomial.monic_X_add_C _, (Polynomial.natDegree_X_add_C _).trans_le l, fun i => ?_,
    by rwa [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]⟩
  rcases i with _ | i
  · rwa [Polynomial.coeff_add, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_add]
  · have : vanishing_ideal_cone_geometry a ((if i = 0 then 1 else 0 : ℤ) : algebraic_closure_Q_in_C) := alpha_k_is_integer (by rw [abs_le]; split_ifs <;> omega) l
    exact ⟨C _, integral_constant_mv_polynomial (σ := m.κ) this, by rw [linear_polynomial_coefficient, aeval_C, map_intCast]⟩
theorem bounded_integer_combination_has_property (o : growth_param_conditions B) (n : card m.κ ≤ B) {c : m.κ → ℤ} (h : ∀ i, |c i| ≤ B) : bounded_moment_condition m (A 1 B) (∑ i, c i • m.z i) :=
  negation_preserves_property m (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements o (by omega)) (mv_poly_binomial_height_bound (k := algebraic_closure_Q_in_C) o n m.z (c := fun i => -c i) fun i => (abs_neg _).trans_le (h i))
    (Finset.sum_add_distrib.symm.trans (Finset.sum_eq_zero fun i _ => by rw [neg_smul, add_neg_cancel]))

theorem h_mu_property (val : ∀ K, ValuationRing (is_O_at_point V K)) {r : ℕ} {x : Fin r → T.R} {y : T.R} (o : growth_param_conditions B) (n : card m.κ ≤ B) (n' : r ≤ B)
    (w_is_grade_zero : ∀ o : Option _, ∃ c : m.κ → ℤ, (∀ i, |c i| ≤ B) ∧ o.elim y x = ∑ i, c i • m.z i) (c0_prime_bound : AlgebraicIndependent algebraic_closure_Q_in_C x)
    (hs : ∀ i, Polynomial.aeval y (minpoly (adjoin algebraic_closure_Q_in_C (range x)) y).derivative * m.z i ∈ adjoin (adjoin algebraic_closure_Q_in_C (range x)) {y})
    (q : Option m.κ → Polynomial (MvPolynomial (Fin r) algebraic_closure_Q_in_C)) (hq : ∀ o, (q o).Monic ∧ Irreducible (q o) ∧ (q o).natDegree ≤ B ∧
      (∀ i, analytic_path_structure B ((q o).coeff i)) ∧ (q o).eval₂ (aeval x : _ →ₐ[algebraic_closure_Q_in_C] T.R) (o.elim y m.z) = 0)
    (iterated_shift_composition : transfer_structure_transfer_structure_and_integral_closure (is_O_at_point ⊤ K) m.z) (l : A 9 B ≤ b) (al : ∀ c, vanishing_ideal_cone_geometry b c → c ∈ is_O_at_point V K) (row : multilinear_decomposition_property (is_O_at_point V ⊤) b)
    (lin : ∀ P : MvPolynomial m.κ (is_O_at_point V ⊤), analytic_path_structure b (map (is_O_at_point V ⊤).subtype P) → ∀ c ∈ adjoin algebraic_closure_Q_in_C (range m.z),
      aeval m.z P * c ∈ adjoin (is_O_at_point V ⊤) (range m.z) → ∃ c' ∈ adjoin (is_O_at_point V ⊤) (range m.z), aeval m.z P * c' = aeval m.z P * c)
    {x₀ : T.X} (Z_F_family : m.triplet_structure V x₀) : (m.closure_transfer_across_spans V ⊤).IsPrime ∧
      let A₀ := Subring.closure ((T.ring_hom_agreement_on_vanishing_elements V K : Set T.R) ∪ range x)
      (∀ i, IsIntegral A₀ (m.z i)) ∧ ∀ D : m.A V ⊤, D.1 = Polynomial.aeval y (minpoly A₀ y).derivative →
        D ∉ m.closure_transfer_across_spans V ⊤ ∧ ∀ i, D.1 * m.z i ∈ adjoin A₀ {y} := by
  generalize hD : Polynomial.aeval y (minpoly (adjoin algebraic_closure_Q_in_C (range x)) y).derivative = D at hs
  obtain ⟨q_bracket_bound, adjusted_quadratic_form, weighted_matrix_sum, qs, ev_negation_identity⟩ := hq none
  obtain ⟨four_arg_typed_product, hk, D1, zero_pos_def, e2⟩ := base_case_zero_index c0_prime_bound q_bracket_bound adjusted_quadratic_form ev_negation_identity hD.symm
  have fiber_norm_scaling : card (Fin r) ≤ B := (Fintype.card_fin r).trans_le n'
  have no : card (Option (Fin r)) ≤ A 1 B := Fintype.card_option.trans_le (gl_scaling_invariance.ad (j := 0) o fiber_norm_scaling (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements o (by omega)))
  have p1 := coefficientwise_valuation_preservation (gl_scaling_invariance.tower_one_lower_bound (j := 1) o) (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer (Polynomial.natDegree_derivative_le _ |>.trans (Nat.sub_le _ _) |>.trans weighted_matrix_sum)) (derivative_coefficient_valuation_bound o fiber_norm_scaling weighted_matrix_sum qs)
  rw [gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence] at p1
  have w_of_EE_identity : ∀ (O : Subring algebraic_closure_Q_in_C) (o : Option _), o.elim y x ∈ adjoin O (range m.z) := fun O o => (w_is_grade_zero o).elim fun c u =>
    u.2 ▸ sum_mem fun i _ => zsmul_mem (subset_adjoin (mem_range_self i)) _
  have D2 : ∀ O, is_O_at_point V K ≤ O → D ∈ adjoin O (range fun o : Option _ => o.elim y x) := fun O u =>
    D1 ▸ measure_ae_in_interval _ fun d => u (al _ (denominator_monotone (p1.2 d) ((gl_scaling_invariance.up le_rfl).trans l)))
  obtain ⟨n1, shift_two, degree_triple⟩ := partial_in_weierstrass (O := is_O_at_point V K) c0_prime_bound q (fun o => (hq o).1)
    (fun o i d => al _ (denominator_monotone (((hq o).2.2.2.1 i).2 d) ((gl_scaling_invariance.base_three_property_automorphism_valuation_transfer le_rfl).trans l))) (fun o => (hq o).2.2.2.2) four_arg_typed_product hD.symm zero_pos_def extract_pl_or_u
    (fun i => iterated_shift_composition.teichmuller_downward pair_action_identity (w_of_EE_identity _) (mul_mem (adjoin_le (range_subset_iff.2 (w_of_EE_identity _)) (D2 _ fun _ a => ⟨trivial, a.2⟩))
      (subset_adjoin (mem_range_self i))) (e2 _ (hs i))) _ (vanishing_set_closure _)
  have h_is_algebraic_6 : ∀ c, vanishing_ideal_cone_geometry b c → c ∈ is_O_at_point V ⊤ := fun c u => ⟨(al c u).1, trivial⟩
  obtain ⟨ν, v1, v2, v3⟩ := irreducible_polynomial_lifting (gl_scaling_invariance.tower_one_lower_bound (j := 1) o) no (coefficientwise_valuation_preservation o weighted_matrix_sum qs) ((MulEquiv.irreducible_iff (optionEquivLeft algebraic_closure_Q_in_C (Fin r)).symm).2 adjusted_quadratic_form)
    (fun c u => h_is_algebraic_6 c (denominator_monotone u ((gl_scaling_invariance.up le_rfl).trans l))) (gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence.trans_le l) row
  choose c c1 c2 using w_is_grade_zero
  choose P poly_q lie_adjoint_and_bilinear_forms using fun a => mv_poly_binomial_height_bound (k := algebraic_closure_Q_in_C) o n m.z (c1 a)
  have p2 := mv_poly_height_bound_mono (valuation_bind (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer n) (gl_scaling_invariance.up no) (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements o (by omega)) (fun a => mv_poly_height_bound_mono (poly_q a) (gl_scaling_invariance.up le_rfl)) p1) ((gl_scaling_invariance.up (construct_submodule_family o 2)).trans l)
  obtain ⟨Q, hQ⟩ := lift fun d => h_is_algebraic_6 _ (p2.2 d)
  have ring_hom_valuation_descend : aeval m.z Q = D := by
    rw [← aeval_map_subtype_eq_aeval, hQ, aeval_bind₁, ← D1]
    exact congrArg (aeval · _) (funext fun a => ((c2 a).trans (lie_adjoint_and_bilinear_forms a)).symm)
  have t_is_divisible_by_p := at_4 (𝔪 := max_bound_bounded_arithmetic_instances_3_2 V) zero_pos_def (ring_hom_valuation_descend ▸ lin Q (hQ ▸ p2))
  have n0 : (1 : T.R) ∉ max_bound_bounded_arithmetic_instances_3_2 V • (adjoin (is_O_at_point V ⊤) (range m.z)).toSubmodule := fun t => by
    obtain ⟨c, u, f, v, e⟩ := one_2 t
    have a : T.ev x₀ f ∈ V := (Subring.closure_le (t := V.toSubring.comap (T.ev x₀ : T.R →+* ℂ))).2 (by
      rintro _ (⟨c, u, rfl⟩ | ⟨i, rfl⟩)
      exacts [(congrArg (· ∈ V) ((T.ev x₀).commutes c)).mpr u.1, Z_F_family.1 i]) ((vanishing_set_closure _ f).2 v)
    have := congrArg (fun f => V.valuation (T.ev x₀ f)) (show 1 = c.1 • f from e)
    simp only [map_one, Algebra.smul_def, map_mul, AlgHom.commutes] at this
    exact (mul_lt_one_of_nonneg_of_lt_one_left zero_le (mem_open_unit_ball_iff_valuation_lt_one.1 u) ((V.valuation_le_one_iff _).2 a)).ne' this
  refine ⟨⟨fun t => n0 ((generator_in_span_modular_pair_constructions m (a := 1)).1 (t.ge trivial)), fun {a a'} u => (p_prime_in_ring _ (fun f => ⟨fun e => v3 f ((hk _).1
    ((aeval_map_subtype_eq_aeval _ _ f).trans e)), fun e => (aeval_map_subtype_eq_aeval _ _ f).symm.trans ((hk _).2 (v1 ▸ map_dvd _ e))⟩) open_unit_ball_is_maximal v2 t_is_divisible_by_p
    (D2 _ fun _ a => ⟨a.1, trivial⟩) (w_of_EE_identity _) (fun i => ?_) ((vanishing_set_closure _ _).1 a.2) ((vanishing_set_closure _ _).1 a'.2) ((generator_in_span_modular_pair_constructions m).1 u)).imp
      (generator_in_span_modular_pair_constructions m).2 (generator_in_span_modular_pair_constructions m).2⟩, n1, fun D' d => ?_⟩
  · have u := degree_triple i
    generalize D * m.z i = f at u
    induction u using Algebra.adjoin_induction with
    | mem _ u => exact subset_adjoin ⟨none, u.symm⟩
    | algebraMap a =>
      exact (Subring.closure_le (t := (adjoin (is_O_at_point V ⊤) _).toSubring)).2 (by
        rintro _ (⟨c, u, rfl⟩ | ⟨i, rfl⟩)
        exacts [(adjoin (is_O_at_point V ⊤) _).algebraMap_mem ⟨c, u.1, trivial⟩, subset_adjoin (R := is_O_at_point V ⊤) ⟨some i, rfl⟩]) a.2
    | add _ _ _ _ u v => exact add_mem u v
    | mul _ _ _ _ u v => exact mul_mem u v
  · rw [← shift_two] at d
    exact ⟨fun t => n0 (t_is_divisible_by_p 1 (one_mem _) (by rw [mul_one, ← d]; exact (generator_in_span_modular_pair_constructions m).1 t)), d ▸ degree_triple⟩

theorem homogeneous_polynomial_division_exists {π : Matrix (Fin (T.n + 1)) m.κ ℤ} {s : m.κ → ℤ} {x : Fin (T.n + 1) → T.R} (hx : x = π.map (Int.cast : ℤ → T.R) *ᵥ m.z)
    (inverse_map_roundtrip : AlgebraicIndependent algebraic_closure_Q_in_C x) (n0_times_c0_cubed_bound : ∀ i, IsIntegral (adjoin algebraic_closure_Q_in_C (range x)) (m.z i)) : ∃ D,
      T.cyclic_vector_property_cartan_subalgebra_spectral ((minpoly (adjoin algebraic_closure_Q_in_C (range x)) (∑ i, s i • m.z i)).natDegree - 1) D ∧ ∀ K V p, m.good_function_structure_probabilistic_independence_bounds V K π s p →
      ∀ (κ : Type) [Field κ] (r : m.A V ⊤ →+* κ), derivations_valuations_frobenius.divisibility_structure r → ∃ D' : m.A V ⊤, D'.1 = D ∧ r D' ≠ 0 ∧ ∀ j b, hat_map_def r j b → r.IsIntegralElem b →
        ∃ a : m.A V ⊤, T.cyclic_vector_property_cartan_subalgebra_spectral ((minpoly (adjoin algebraic_closure_Q_in_C (range x)) (∑ i, s i • m.z i)).natDegree - 1 + j) a.1 ∧ r D' * b = r a := by
  subst hx
  have := IsIntegrallyClosed.of_equiv inverse_map_roundtrip.aevalEquiv.toRingEquiv
  have hD := centralizing_element.hom (π.map (Int.cast : ℤ → T.R) *ᵥ m.z) (fun i => centralizing_element.vanishing_sum _ _ fun j _ => centralizing_element.int_cast_is_poly_of_degree_le (π i j) (m.integer_matrix_one j)) (∑ i, s i • m.z i)
    (centralizing_element.vanishing_sum _ _ fun j _ => zsmul_eq_mul (m.z j) (s j) ▸ centralizing_element.int_cast_is_poly_of_degree_le (s j) (m.integer_matrix_one j)) (IsIntegral.sum _ fun i _ => (n0_times_c0_cubed_bound i).zsmul _)
  refine ⟨_, hD, fun K V p g κ _ r hr => ?_⟩
  obtain ⟨D', a, a', c⟩ := centralizing_element.box_sum_over_finite_set (π.map (Int.cast : ℤ → T.R) *ᵥ m.z)
    (fun i => sum_mem fun j _ => mul_mem (intCast_mem _ (π i j)) (m.z_in_A_V_K V j))
    ⟨_, sum_mem fun i _ => zsmul_mem (m.z_in_A_V_K V i) (s i)⟩ inverse_map_roundtrip _ (fun S c z => Subring.closure_le.2 (by
      rintro _ (⟨b, a, rfl⟩ | ⟨i, rfl⟩); exacts [c b a.1, z i])) g.partial_in_weierstrass.2.1 (IsIntegral.sum _ fun i _ => (g.partial_in_weierstrass.2.1 i).zsmul _)
    g.partial_in_weierstrass.2.2 r hr
  exact ⟨D', a, a', fun j b u v => (c b v).elim (lift_integral_element_via_valuation m V r hr _ D' (a ▸ hD) j b u)⟩

theorem existence_of_bounded_rel_index (R : ℕ) (E : Finset T.R) (h : ∀ f ∈ E, bounded_moment_condition m R f) :
    ∃ A, valuation_frobenius_approximation.OpSubgroupStructure m A ∧ (∀ f ∈ E, f ∈ T.span_implies A) ∧ A.relIndex m.Γ ∣ R.factorial ^ E.card := by
  classical
  choose Q q_bracket_bound pm_identity ev_negation_identity four_arg_typed_product using fun f : E => h f f.2
  have r : ∀ f a, a ∈ (Q f).roots.toFinset ↔ (Q f).eval a = 0 := fun f a =>
    Multiset.mem_toFinset.trans (Polynomial.mem_roots (q_bracket_bound f).ne_zero)
  have fx : ∀ f (g : m.Γ) a, (Q f).eval a = 0 → (Q f).eval (T.ρ g a) = 0 := fun f g a u => by
    have e : (Q f).map (T.ρ g : T.R →+* T.R) = Q f := Polynomial.ext fun i => (Polynomial.coeff_map _ i).trans
      ((m.full _).2 ((ev_negation_identity f i).elim fun P u => eta_in_adjoin_extension.2 ⟨P, u.2.symm⟩) g g.2)
    have := Polynomial.eval₂_at_apply (p := Q f) (T.ρ g : T.R →+* T.R) a
    rwa [← Polynomial.eval_map, e, u, map_zero] at this
  let act : ∀ f, MulAction m.Γ (Q f).roots.toFinset := fun f =>
    { smul g a := ⟨T.ρ g a, (r f _).2 (fx f g _ ((r f _).1 a.2))⟩
      one_smul a := Subtype.ext (DFunLike.congr_fun (map_one T.ρ) a.1)
      mul_smul g g' a := Subtype.ext (rho_mul_graded_algebra_evaluation_complex g.1 g'.1 a.1) }
  let φ := Pi.monoidHom fun f => MulAction.toPermHom m.Γ (Q f).roots.toFinset
  have k : (φ.ker.map m.Γ.subtype).subgroupOf m.Γ = φ.ker := Subgroup.comap_map_eq_self_of_injective Subtype.val_injective _
  obtain ⟨C, c1, c2, abs_le_one_cases⟩ : ∃ C ∈ T.Op, C ≤ m.Γ ∧ ∀ a ∈ Finset.univ.biUnion fun f => (Q f).roots.toFinset, a ∈ T.span_implies C := by
    generalize (Finset.univ.biUnion fun f => (Q f).roots.toFinset) = s
    induction s using Finset.induction_on with
    | empty => exact ⟨_, m.op.1, le_rfl, by simp⟩
    | insert a s _ ih =>
      obtain ⟨C, c1, c2, abs_le_one_cases⟩ := ih
      obtain ⟨C', d1, d2⟩ := T.cocycle_ray_open a
      exact ⟨C ⊓ C', (T.up C c1).2.1 _ d1, inf_le_left.trans c2, (Finset.forall_mem_insert _ _ _).2
        ⟨fun g u => d2 g u.2, fun a v g u => abs_le_one_cases a v g u.1⟩⟩
  refine ⟨φ.ker.map m.Γ.subtype, ⟨(T.up C c1).1 _ fun g u => ⟨⟨g, c2 u⟩, funext fun f => Equiv.ext fun a => Subtype.ext
    (abs_le_one_cases a.1 (Finset.mem_biUnion.2 ⟨f, Finset.mem_univ f, a.2⟩) g u), rfl⟩, Subgroup.map_subtype_le _, k.symm ▸ inferInstance⟩, ?_, ?_⟩
  · rintro f u _ ⟨g, v, rfl⟩
    exact congrArg Subtype.val (DFunLike.congr_fun (congrFun v ⟨f, u⟩) ⟨f, (r ⟨f, u⟩ f).2 (four_arg_typed_product ⟨f, u⟩)⟩)
  · rw [Subgroup.relIndex, k, Subgroup.index_ker, ← Fintype.card_coe E, ← Finset.card_univ, ← Finset.prod_const]
    refine (Subgroup.card_subgroup_dvd_card _).trans (Nat.card_pi.dvd.trans (Finset.prod_dvd_prod_of_dvd _ _ fun f _ => ?_))
    rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_coe]
    exact Nat.factorial_dvd_factorial ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (pm_identity f)))

theorem tag_of : subring_containment_property := fun _ m => existence_of_bounded_rel_index m

theorem fermat_like_result {F : ℕ → ℕ} (g : fast_growing_structure F) (partial_in_weierstrass : h_prime_avoidance_finite_basis F) (eigenvalue_trivial_under_prime_order : derivative_integral_condition F) (h_integral_dependent : integral_dependent_polynomial F) (flt : matrix_vector_solution_existence F) (fixed_point_and_prime_existence_result : valuation_and_prime F) : uniform_good_prime_statement (iterate_99 F) := by
  classical
  intro T m R ms
  obtain ⟨π, x, s, ⟨x0, hx, c0_prime_bound, n0_times_c0_cubed_bound⟩, hs⟩ := eigenvalue_trivial_under_prime_order T m R ms.1
  obtain ⟨proj_second_component, -, ⟨x₀, r₀⟩, -⟩ := partial_in_weierstrass T m R ms.1
  obtain ⟨o, n, -, n', -⟩ := id ms.1
  have ch := g.prod_pow_units o
  have f_preserves_bound : ∀ {a}, R ≤ a → growth_param_conditions a := fun l => o.trans l
  replace n' : T.n + 1 ≤ F R := (gl_scaling_invariance.ad (j := 0) o n' (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements o (by omega))).trans g.A_j_le_F
  have sf : ∀ {c : m.κ → ℤ}, (∀ i, |c i| ≤ F R) → bounded_moment_condition m (F (F R)) (∑ i, c i • m.z i) := fun h =>
    (bounded_integer_combination_has_property m (f_preserves_bound ch.2.1) (by omega) h).up g.A_j_le_F
  choose q hq using fun a : Option m.κ => h_integral_dependent T m (F (F R)) ms.1.up x (a.elim (∑ i, s i • m.z i) m.z)
    (fun b => by rw [hx, basis_vector_as_linear_combination]; exact sf (x0 b)) c0_prime_bound n0_times_c0_cubed_bound (by
      rcases a with _ | i
      · exact sf fun i => (hs i).1
      · simpa [Pi.single_apply] using sf (c := Pi.single i 1) fun j => by
          rw [Pi.single_apply, abs_le]
          split_ifs <;> omega)
  obtain ⟨D, d1, d2⟩ := homogeneous_polynomial_division_exists m (s := s) hx c0_prime_bound n0_times_c0_cubed_bound
  refine ⟨π, s, _, D, ?_, d1, fun b l => ?_⟩
  · have := (hq none).2.2.1
    have := (congrArg Polynomial.natDegree (base_case_zero_index (y := ∑ i, s i • m.z i) c0_prime_bound (hq none).1 (hq none).2.1 (hq none).2.2.2.2 rfl).1).ge.trans
      Polynomial.natDegree_map_le
    omega
  have iterated_shift_composition : transfer_structure_transfer_structure_and_integral_closure (is_O_at_point ⊤ (adjoin_set_from_b b)) m.z := combine_tori proj_second_component fun P u d => ⟨trivial, algebraic_in_bounded_set (fast_growing_bounds_algebraic.K.P.algebraic_element_preserved_forward (algebraMap algebraic_closure_Q_in_C ℂ) (u.1.2 d))⟩
  refine ⟨relation_monotone_zero_level m iterated_shift_composition inferInstance, fun p hp t V v => ?_⟩
  have t' : F b < p := (g.max_bound_bounded_arithmetic_instances_3_2 1).trans_lt t
  have := g.inverse_right_mul_eq_one b
  suffices G : m.good_function_structure_probabilistic_independence_bounds V (adjoin_set_from_b b) π s p from ⟨G, d2 _ V p G⟩
  obtain ⟨submatrix_2, gen, etale_and_subring⟩ := subalgebra_etale_solvability.lift_preserves_property_probabilistic_independence_bounds g partial_in_weierstrass flt ms p hp (show F (F (F R)) < p by omega) V v (adjoin_set_from_b b) (bounded_set_monotone_bounded_integer_matrix_constructions (show F (F R) ≤ b by omega))
  have ok := subalgebra_etale_solvability.integral_at_top flt (b := F (F (F (F R)))) (f_preserves_bound (by omega)) (g.inverse_right_mul_eq_one _) p hp (by omega) V v
  obtain ⟨ν, _, γ, c, u, e⟩ := subalgebra_etale_solvability.def_dense_subspace_set (b := F R) fun P : MvPolynomial m.κ algebraic_closure_Q_in_C => aeval m.z P = 0
  rw [← proj_second_component] at e
  replace c : 1 + card ν ≤ F (F R) := (gl_scaling_invariance.ad (f_preserves_bound ch.2.1) (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements (f_preserves_bound ch.2.1) (by omega)) (c.trans (gl_scaling_invariance.nat_poly_bound_growth_bound_predicates (f_preserves_bound ch.2.1)
    (gl_scaling_invariance.ad (j := 0) (f_preserves_bound ch.2.1) le_rfl (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements (f_preserves_bound ch.2.1) (by omega))) (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer (by omega))))).trans g.A_j_le_F
  choose γ' e' using fun l => lift fun a => (ok ⊤ le_top).al _ (denominator_monotone ((u l).1.2 a) (by omega))
  have Z_F_family := r₀.scaled_y0 p hp (by omega) V v
  have z : ((F R : ℕ) : ℤ) ≤ F (F (F R)) := by omega
  obtain ⟨p1, p2⟩ := h_mu_property m (fun _ => subalgebra_etale_solvability.val) (B := F (F (F R))) (f_preserves_bound (by omega)) (by omega) (by omega)
    (Option.rec ⟨s, fun i => (hs i).1.trans z, rfl⟩ fun a => ⟨π a, fun i => (x0 a i).trans z, (congrFun hx a).trans (basis_vector_as_linear_combination m π a)⟩)
    c0_prime_bound (fun i => (hs i).2) q hq iterated_shift_composition (g.le _) (ok _ bounded_set_monotone_bounded_integer_matrix_constructions).al
    (fun σ ν _ _ M a b c x d e => ((ok ⊤ le_top).flt σ Unit ν (fun _ => M) a b (fun _ => c) x (fun _ => d) fun _ => e).imp
      fun _ h => h ())
    (fun P u' c' a w => by
      obtain ⟨y, one_le_y_x, y2⟩ := (ok ⊤ le_top).linear_combination_of_evaluations (by omega) (fun l => (e' l).symm ▸ mv_poly_height_bound_mono (u l).1 (by omega)) ((funext e').symm ▸ e)
        (μ := Unit) (ρ := Unit) (fun _ _ => P) (by rw [Fintype.card_unit, one_mul]; omega) (by omega) (fun _ _ => u')
        (x := fun _ => c') (fun _ => a) fun _ => by simpa using w
      exact ⟨y (), one_le_y_x (), by simpa using y2 ()⟩) Z_F_family
  subst hx
  exact ⟨⟨v, ((fixed_point_and_prime_existence_result b (f_preserves_bound (by omega))).1 p hp t' V v v).1⟩, p1, submatrix_2, gen, ⟨x₀, Z_F_family⟩, etale_and_subring, apply_group_element_at_index m iterated_shift_composition, c0_prime_bound, p2⟩
end fast_growing_bounds_algebraic.M.adjoin_coefficient_transfer
