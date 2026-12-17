import Proofs.theta_proportionality_lift

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.teichmuller_lifting_and_ramification.N
open Matrix almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2 almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.K almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.A almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.modulus_exponent_shifted
open matrix_degree_bounded (transcendental_witness refined_local_solution_data multiplier_structure transpose_2 le_pow_base_bound map_int_to_rat Over bool_eq total_variable_type)
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime] {e : good_tuple_structure_polynomial_representation_and_determinant_solvers C p} {d M : ℕ} {a b : refined_local_solution_data e.v C e.s 3} {α β : sq_matrix D.n ℚ}
  {x : a.R →+* e.v.V} {k : sq_matrix e.s.N e.v.V} {y y' : vec_2 D.n ℝ} {E E' : Matrix (Fin e.s.N) (Fin D.n) ℂ} {φ : a.R →+* a.R}
  {G : sq_matrix e.s.N a.R}

variable (a) in
def function_definable {B : Type} [CommRing B] (ι : a.R →+* B) (is_pull_family : (B →+* e.v.V) → vec_2 D.n ℝ → sq_matrix D.n ℚ → Prop) (g : Fin (C.r 3) → B) (i : Fin (C.r 3))
    (f : Fin (C.r 3) → a.R) : Prop := ∀ (s : B →+* a.R) φ x y E, ∀ γ ∈ D.tag_of 3, s.comp ι = .id _ → Lift p φ → x (s (g i)) ≠ 0 →
  (∀ l, s (g l) = s (g i) * φ (f l)) → a.is_pull_family x y E → is_pull_family (x.comp s) y (e.δ * map_int_to_rat γ.1) → matrix_degree_bounded.period_domain_seminorm_axiom_bundle e.v C (e.δ * map_int_to_rat γ.1) y
variable (e) in
def main_hypothesis_bundle_derivations_valuations_frobenius : Prop := ∀ a ∈ e.𝒜 3, ∃ i f, ∃ (B : Type) (_ : CommRing B) (ι : a.R →+* B), ∃ is_pull_family g κ ε, total_variable_type a i f ∧
  matrix_degree_bounded.weight_pair_condition a ι is_pull_family g κ ε i (transcendence_flatness_framework e) ∧ matrix_degree_bounded.witness_condition_for_pair a a ι is_pull_family g i f ∧ function_definable a ι is_pull_family g i f
theorem integral_closure_via_regular_element {R S : Type} [CommRing R] [CommRing S] [IsDomain R] [IsIntegrallyClosed R] {η : R →+* S} (j : Function.Injective η)
    {v z : S} (r : IsRegular v) (h : v ∈ η.range) (h' : v * z ∈ η.range) (i : η.IsIntegralElem z) : ∃ y, η y = z := by
  obtain ⟨v, rfl⟩ := h
  obtain ⟨w, q⟩ := h'
  obtain ⟨P, m, u⟩ := i
  have := j.nontrivial
  have i := IsFractionRing.injective R (FractionRing R)
  have n : algebraMap R (FractionRing R) v ≠ 0 := (map_ne_zero_iff _ i).2 fun t => r.ne_zero (t ▸ map_zero η)
  have s := Polynomial.scaleRoots_eval₂_mul (p := P) η z v
  rw [u, mul_zero, ← q, Polynomial.eval₂_at_apply, map_eq_zero_iff _ j] at s
  have t := Polynomial.scaleRoots_eval₂_mul (p := P) (algebraMap R (FractionRing R)) (algebraMap _ _ w / algebraMap _ _ v) v
  rw [mul_div_cancel₀ _ n, Polynomial.eval₂_at_apply, s, map_zero] at t
  obtain ⟨y, c⟩ := IsIntegrallyClosed.isIntegral_iff.1 ⟨P, m, (mul_eq_zero.1 t.symm).resolve_left (pow_ne_zero _ n)⟩
  rw [eq_div_iff n, ← map_mul, mul_comm] at c
  exact ⟨y, r.left ((map_mul η _ _).symm.trans ((congrArg η (i c)).trans q))⟩
theorem equivariance_transfer (o : (prod_pow_units a φ G).base_change_data p e.H e.μ ⊤) (h : x.comp φ = e.σ'.comp x ∧ G.map x * k = k.map e.σ' * e.G₀) : lifting_condition_teichmuller_lift_congruence a φ G x k :=
  ⟨1, h.1 ▸ taylor_eval_irrelevant_extra_data (e.K.one_2 o (prime_span_is_prime (e := e) e.pad) _) _ _, h.2.trans (one_mul _).symm⟩
theorem galois_module_characterization_teichmuller_lift_congruence {g : sq_matrix e.s.N ℂ} : (∃ g' ∈ algebraic_group_decomposition.G e.H ⊤ (⊤ : Subring ℂ), weight_condition_commute_frobenius p e.H e.μ ℂ * g = (p : ℂ) • g') ↔ g ∈ algebraic_group_decomposition.G e.H ⊤ ⊤ := by
  have n : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have t : ∀ u, e.H.nat_poly_bound_growth_bound_predicates e.μ u ∈ algebraic_group_decomposition.G e.H ⊤ (⊤ : Subring ℂ) := fun u =>
    Submonoid.mem_sup_left (Submonoid.subset_closure ⟨_, u, trivial, trivial, rfl⟩)
  have q : weight_condition_commute_frobenius p e.H e.μ ℂ = (p : ℂ) • e.H.nat_poly_bound_growth_bound_predicates e.μ (Units.mk0 _ n)⁻¹ := by
    rw [frobenius_lift_framework.graded_structure.nat_poly_bound_growth_bound_predicates, ← diagonal_smul]
    refine congrArg diagonal (funext fun i => ?_)
    have := abs_le.1 (modulus_exponent_shifted.power_bounds e.toapprox_condition_A i)
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_sub₀ n]
    simp [div_eq_mul_inv]
  rw [q, smul_mul_assoc]
  refine ⟨fun ⟨g', u, w⟩ => ?_, fun h => ⟨_, mul_mem (t _) h, rfl⟩⟩
  have := mul_mem (t (Units.mk0 _ n)) u
  rwa [← smul_right_injective _ n w, ← mul_assoc, show e.H.nat_poly_bound_growth_bound_predicates e.μ (Units.mk0 _ n) * e.H.nat_poly_bound_growth_bound_predicates e.μ (Units.mk0 _ n)⁻¹ = 1 from
    (diagonal_mul_diagonal _ _).trans (congrArg diagonal (funext fun i => by
      rw [← Units.val_mul, ← mul_zpow, mul_inv_cancel, _root_.one_zpow, Units.val_one])), one_mul] at this
variable (t : quaternion_structure e) (cr : main_hypothesis_bundle_derivations_valuations_frobenius e)
include t cr
theorem ex_neg_mul_ex_eq_one : root_system_parameters e := fun a m φ l => by
  obtain ⟨i, f, B, _, ι, is_pull_family, g, κ, ε, co, matrix_block_embedding, cg, -⟩ := cr a m
  obtain ⟨b, m', h, η, ψ, Γ, n, lc, -, o, -, u, a1, a2⟩ := existence_of_specialization_data t m co matrix_block_embedding cg
  obtain ⟨G, φ', o', l', c, Y, w, q⟩ := (use t.ext.1 t.ext.2 _ _ _ (prod_pow_units a φ 0) _ η (lift_condition_for_members m) global_lift_condition (t_is_divisible_by_p m) h o
    ⟨prime_in_base_ring, lc.2.1, lc.2.2.2.1, fun z => let ⟨r, k, q⟩ := lc.2.2.1 z; ⟨k, r, q⟩⟩ lc.1.1).2 a1 a2 φ l
  refine ⟨G, o', h, n, fun x k ⟨d, α, c₁, c₂, E, c₃, c₄⟩ v => ?_⟩
  obtain ⟨x', rfl, -⟩ := lc.2.2.2.2.2 _ x e.pad.2 v
  simpa using ((equivariance_transfer o (u x' k ⟨d, α, c₁, c₂, E, lc.2.2.2.2.1 _ _ _ c₃, c₄⟩)).lift m' (taylor_eval_irrelevant_extra_data w _ _)).teichmuller_downward m' m lc.1.2 c (trivial_intertwining_iff_identity.2 q)
theorem lift_to_extended_index : strict_weight_vanishing e.H e.μ e.G₀ ∧ ∀ M, ∀ a ∈ e.𝒜 M, ∀ x k, growth_bound_structure a x k → ∀ φ, Lift p φ → IsUnit (x (restricted_submatrix_determinant e.H e.μ (epsilon_lift a φ))) := by
  have ex := ex_neg_mul_ex_eq_one t cr
  obtain ⟨i, f, B, _, ι, is_pull_family, g, κ, ε, co, matrix_block_embedding, cg, -⟩ := cr _ e.h_pull_family.1
  obtain ⟨b, m', h, η, ψ, Γ, -, lc, -, o, fl, u, -⟩ := existence_of_specialization_data t e.h_pull_family.1 co matrix_block_embedding cg
  obtain ⟨x, ⟨k, z⟩, -⟩ := den m' 1 (p_prime_in_ring m').not_dvd_one
  have v := z.gamma_in_level3_implies_L_property m'
  have i : structure_involution_properties e fun a x _ => ∀ φ, Lift p φ → IsUnit (x (restricted_submatrix_determinant e.H e.μ (epsilon_lift a φ))) := fun _ _ a m b m' η g d α w v o x k _ =>
    ⟨fun s ψ l => (lift_exists_teichmuller_lift_congruence m).elim fun φ l' => (isunit_equiv_across_lifts ex m m' w v o l' l).1 (s φ l'),
      fun s φ l => (lift_exists_teichmuller_lift_congruence m').elim fun ψ l' => (isunit_equiv_across_lifts ex m m' w v o l l').2 (s ψ l')⟩
  refine ⟨?_, fun M a m x' k' w => (predicate_equiv_base_point i m w).2 ((predicate_equiv_base_point i e.h_pull_family.1 (z.map m' e.h_pull_family.1 (Nat.coprime_one_left p) positive_d lc.1.2)).1
    fun φ l => (isunit_equiv_across_lifts ex m' e.h_pull_family.1 (Nat.coprime_one_left p) positive_d lc.1.2 o.pad.2 l).1 (IsUnit.map x ?_))⟩
  · rw [← nonsing_inv_mul_cancel_left _ e.G₀ (bounded_det_F (map_weight_support_and_adic_conditions_3 v.1 e.σ')), ← (u x k z).2]
    exact relation_mul_limit_integral_valuation (product_inverse_in_S (quotient_ker_map_first v.2 _) (bounded_det_F (map_weight_support_and_adic_conditions_3 v.1 e.σ'))) (relation_mul_limit_integral_valuation (quotient_ker_map_first fl x) v.2)
  · rw [(epsilon_lift_satisfies_predicate ex m' o.pad.2).is_lift_unique m' ⟨o, 1, (p_prime_in_ring m').not_dvd_one, fun x k z _ => equivariance_transfer o (u x k z)⟩]
    exact (use e.can e.lt.2.2 _ _ _ o b.R).2.2.2.1 fl
variable (m : a ∈ e.𝒜 3) (l : Lift p φ)
include m l
theorem prime_exponent_existence (fl : strict_weight_vanishing e.H e.μ (epsilon_lift a φ)) (h : a.is_pull_family x y E) :
    ∃ γ ∈ D.tag_of 3, matrix_degree_bounded.period_domain_seminorm_axiom_bundle e.v C (e.δ * map_int_to_rat γ.1) y ∧ matrix_degree_bounded.shift_le_x a a p φ (epsilon_lift a φ) (e.δ * map_int_to_rat γ.1) x y := by
  have ex := ex_neg_mul_ex_eq_one t cr
  obtain ⟨i, f, B, _, ι, is_pull_family, g, κ, ε, co, matrix_block_embedding, cg, scale_integer_matrix⟩ := cr a m
  obtain ⟨b, m', r, η, ψ, Γ, -, lc, ⟨s, ε', n, u, w, s1, s2, ⟨v, v1, v2, v3⟩, existence_bound_nat_param, c1⟩, o, -, z, -⟩ := existence_of_specialization_data t m co matrix_block_embedding cg
  have c : ψ.comp η = η.comp φ := RingHom.ext fun r => (den m').eq e.pad.1 p_is_nonunit prime_in_base_ring fun x ⟨k, q⟩ =>
    (DFunLike.congr_fun (z x k q).1 _).trans (DFunLike.congr_fun (lift_commute_and_matrix_identity ex m ⟨(lift_to_extended_index t cr).1, t.energy_vector.1⟩ l fl
      (q.map m' m (Nat.coprime_one_left p) positive_d lc.1.2)).1 r).symm
  obtain rfl := ((epsilon_lift_satisfies_predicate ex m l).pull m' m c lc.1 o.pad.2).is_lift_unique m' ⟨o, 1, (p_prime_in_ring m').not_dvd_one, fun x k q _ => equivariance_transfer o (z x k q)⟩
  obtain ⟨-, good_dim, bounded_integrality_implies_subring, -, -, h_depends⟩ := e.p_adic_norm_formula p _ _ _ Fact.out (t_is_divisible_by_p m)
  have nat_log_eval := (h_depends _ η _ ⟨prime_in_base_ring, lc.2.1, lc.2.2.2.1, fun z => let ⟨r, k, q⟩ := lc.2.2.1 z; ⟨k, r, q⟩⟩).2.1
  have c' : ∀ r, ψ (η r) = η (φ r) := DFunLike.congr_fun c
  rw [(sup_eq_left (a := η.range)).2 (Subring.closure_le.2 (Set.range_subset_iff.2 fun l => ⟨_, (c' (f l)).symm⟩))] at v1 v3
  choose s₀ hs using fun z => integral_closure_via_regular_element nat_log_eval v2 v1 (v3 z) (s1 ▸ (matrix_block_embedding.1.to_isIntegral z).map s)
  obtain ⟨s₀, rfl⟩ : ∃ s₀ : B →+* a.R, η.comp s₀ = s := ⟨⟨⟨⟨s₀, nat_log_eval (by simp [hs])⟩, fun _ _ => nat_log_eval (by simp [hs])⟩, nat_log_eval (by simp [hs]),
    fun _ _ => nat_log_eval (by simp [hs])⟩, RingHom.ext hs⟩
  replace s1 : s₀.comp ι = .id _ := RingHom.ext fun r => nat_log_eval (DFunLike.congr_fun s1 r)
  replace s2 : ∀ l, s₀ (g l) = s₀ (g i) * φ (f l) := fun l => nat_log_eval ((s2 l).trans (by rw [map_mul, c']; rfl))
  have h' : a.is_pull_family ((x.comp s₀).comp ι) y E := (congrArg x.comp s1).symm ▸ h
  obtain ⟨_, ⟨γ, g1, γ', g2, rfl⟩, -, q⟩ := exists_beta_in matrix_block_embedding h'
  replace q := q _ (inv_mem g2)
  rw [← mul_assoc, ← show int_vec_to_rat _ = _ * map_int_to_rat _ from character_mul_homomorphism _ γ', inv_mul_cancel, gamma_map_mul_inverse, one_mul] at q
  obtain ⟨s', j⟩ := theta_proportionality matrix_block_embedding q
  obtain ⟨E', h₂⟩ := exists_specialized_factorization (ψ := x.comp φ) (s := s' * x (s₀ (g i))) co m ((t.hh ⟨γ, g1, 1, one_mem _,
    ((congrArg (· * _) gamma_map_mul_inverse).trans (one_mul _)).symm⟩).1.2.1.2 y (convergence_from h).choose_spec.1) fun l => (j l).trans (by
      rw [RingHom.comp_apply, s2 l, map_mul, MulMemClass.coe_mul, mul_assoc]; rfl)
  refine ⟨γ, g1, scale_integer_matrix s₀ φ x y E γ g1 s1 l (proportional_entries_from co matrix_block_embedding q h₂).1 s2 h q, E, E', h, h₂, smul_right_injective _
    (pow_ne_zero ε' (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero : (p : ℂ) ≠ 0)) ?_⟩
  refine (smul_comm _ _ _).trans ?_
  simp only [c1 _ _ _ _ _ _ q h' h₂, ← Matrix.smul_mul]
  refine congrArg (· * E) (Matrix.ext fun i j => ?_)
  have : p * ∑ k, s₀ (u k) * φ (w k i j) = p ^ ε' * epsilon_lift a φ i j := nat_log_eval (by simpa [Matrix.sum_apply, c'] using congrFun₂ existence_bound_nat_param i j)
  simpa [Matrix.sum_apply] using congrArg (e.v.V.subtype.comp x) this
theorem exists_gamma_beta_factorization (vanishing_implies_first_zero : uniqueness_of_fixed_element) (trace_sequence : type_one_condition D e.δ) (fl : strict_weight_vanishing e.H e.μ (epsilon_lift a φ)) (c : d.Coprime p) (u : multiplier_structure D D d α) (h : a.is_pull_family x (transpose_2 α e.c) E) :
    ∃ γ ∈ D.tag_of 3, ∃ β', multiplier_structure D D d β' ∧ e.δ * map_int_to_rat γ.1 * α = β' * e.δ ∧ matrix_degree_bounded.shift_le_x a a p φ (epsilon_lift a φ) (e.δ * map_int_to_rat γ.1) x (transpose_2 α e.c) := by
  obtain ⟨k, o⟩ := exists_scaling_witness m c u h
  have o' : growth_bound_structure a x k := ⟨d, α, c, u, o⟩
  obtain ⟨α', β, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, E₁, E', o₁, o₂, q⟩ := t.jet_universe_contains_special_set a m x d α k c u o
  obtain ⟨r1, r2⟩ := lift_commute_and_matrix_identity (ex_neg_mul_ex_eq_one t cr) m ⟨(lift_to_extended_index t cr).1, t.energy_vector.1⟩ l fl o'
  obtain ⟨γ, g, -, E₂, E₂', tolerance_epsilon, term_qobevq, q'⟩ := prime_exponent_existence t cr m l fl h
  obtain ⟨γ₂, g₂, -, rfl⟩ := ((a.fr _ _ _ (r1 ▸ o₂)).2.2 _ _).1 term_qobevq
  rw [← r2, mul_nonsing_inv_cancel_right _ _ (bounded_det_F (o'.gamma_in_level3_implies_L_property m).1), is_lift_unique m o₁ tolerance_epsilon, ← eq_int_cast_map, Matrix.mul_assoc, ← mul_integral_extension_automorphism_4] at q
  have tm : ∀ {α β}, type_one_condition D α → type_one_condition D β → type_one_condition D (α * β) := fun s s' z w => by rw [← mulVec_mulVec, s' z w, s z w]
  have := (vanishing_implies_first_zero D C).2 _ _ _ _ _ _ _ (a.fr _ _ _ term_qobevq).2.1 (mul_integral_extension_automorphism_3 (unit_for g₂) a_le_t_minus_invR_times_J_with_Q.1) (t.hh ⟨γ, g, 1, one_mem _,
    ((congrArg (· * _) gamma_map_mul_inverse).trans (one_mul _)).symm⟩).1 (tm ((vanishing_implies_first_zero D C).1 _ g₂) a3) (tm trace_sequence ((vanishing_implies_first_zero D C).1 _ g))
    (smul_right_injective _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero : (p : ℂ) ≠ 0) (q.trans q'.symm))
  exact ⟨γ, g, int_vec_to_rat γ₂ * α', one_mul d ▸ mul_integral_extension_automorphism_3 (unit_for g₂) a1, by rw [← this, mul_assoc, a2, mul_assoc], E₂, E₂', tolerance_epsilon, term_qobevq, q'⟩
theorem exists_g_scalar_multiple (ind : interpolation_property) (inc : ∀ (R k k' : Type) [CommRing R] [IsDomain R] [Field k] [Field k'] (x : R →+* k) (x' : R →+* k') g,
    p_adic_complete_regular p R → Lie.is_good_transform e.H.L g → g.map x ∈ algebraic_group_decomposition.G e.H ⊤ ⊤ → g.map x' ∈ algebraic_group_decomposition.G e.H ⊤ ⊤) :
    ∃ g ∈ algebraic_group_decomposition.G e.H ⊤ (⊤ : Subring ℂ), matrix_map_subtype e ((epsilon_lift a φ).map x) = (p : ℂ) • g := by
  have ex := ex_neg_mul_ex_eq_one t cr
  obtain ⟨g, u, q⟩ := (epsilon_lift_satisfies_predicate ex m l).1.wn
  have z : ∀ x : a.R →+* e.v.V, matrix_map_subtype e ((epsilon_lift a φ).map x) = weight_condition_commute_frobenius p e.H e.μ ℂ * g.map (e.v.V.subtype.comp x) := fun x =>
    (congrArg (Matrix.map · (e.v.V.subtype.comp x)) q).trans (Matrix.map_mul.trans (by rw [map_weight_support_and_adic_conditions_4]))
  obtain ⟨x', ⟨k, o⟩, -⟩ := den m 1 (p_prime_in_ring m).not_dvd_one
  have := (e.p_adic_norm_formula p _ _ _ Fact.out (t_is_divisible_by_p m)).2.1
  refine z x ▸ galois_module_characterization_teichmuller_lift_congruence.2 (inc _ _ _ (e.v.V.subtype.comp x') _ g prime_in_base_ring u.1 (galois_module_characterization_teichmuller_lift_congruence.1 (z x' ▸ ?_)))
  obtain ⟨Y, w, s⟩ := o.predicate_from_base_condition ex m l
  have v := (lift_condition_for_members m).implies_conditions Fact.out (prime_span_is_prime (e := e) e.pad) w.1 w
  have y := inc _ _ _ (IsLocalRing.residue _) e.v.V.subtype Y e.pad v.1.1 (by
    refine Set.mem_of_eq_of_mem (sub_eq_zero.1 ((congrArg _ (map_one (IsLocalRing.residue _).mapMatrix).symm).trans ((map_sub (RingHom.mapMatrix _) Y 1).symm.trans ?_))) (one_mem _)
    exact Matrix.ext fun i j => (IsLocalRing.residue_eq_zero_iff _).2 fun n => p_is_nonunit (isUnit_of_dvd_unit (v.2 i j) n))
  have r := bounded_det_F (o.gamma_in_level3_implies_L_property m).1
  obtain ⟨d, α, c, u, o⟩ := o
  obtain ⟨-, β, -, -, -, a_le_t_minus_invR_times_J_with_Q, E, E', o₁, o₂, q⟩ := t.jet_universe_contains_special_set a m x' d α k c u o
  obtain ⟨g₁, i₁, rfl⟩ := e.F.property_downward _ _ a m a m _ _ _ _ _ _ o₁ o₂
  obtain ⟨g₂, i₂, q₂⟩ := ind D _ _ e.H p 1 β _ E e.hH.2.1.symm e.hH.1 Fact.out e.K.hp.2 ((pow_one p).symm ▸ a_le_t_minus_invR_times_J_with_Q.1) a_le_t_minus_invR_times_J_with_Q.2.1
    (a.fr _ _ _ o₁).2.1
  rw [Matrix.mul_assoc, show E * le_pow_base_bound β = g₂ * E from q₂, ← Matrix.mul_assoc, ← Matrix.smul_mul] at q
  refine ⟨_, mul_mem y (mul_mem i₁ i₂), ?_⟩
  rw [← mul_smul_comm, matrix_congruence_left_cancellation o₁ q, ← mul_nonsing_inv_cancel_right k ((epsilon_lift a φ).map x') r, s, mul_assoc Y, map_mul]
  rfl
omit m l
theorem main_conclusion_under_induction (vanishing_implies_first_zero : uniqueness_of_fixed_element) (trace_sequence : type_one_condition D e.δ) (ind : interpolation_property) (inc : ∀ (R k k' : Type) [CommRing R] [IsDomain R] [Field k] [Field k']
    (x : R →+* k) (x' : R →+* k') g, p_adic_complete_regular p R → Lie.is_good_transform e.H.L g → g.map x ∈ algebraic_group_decomposition.G e.H ⊤ ⊤ → g.map x' ∈ algebraic_group_decomposition.G e.H ⊤ ⊤) :
    matrix_degree_bounded.lift_compatibility_conditions e.v C e.s e.H e.𝒜 epsilon_lift e.c e.δ :=
  have ex := ex_neg_mul_ex_eq_one t cr
  { epsilon_lift_property := fun _ _ m _ => epsilon_lift_property ex m
    iso := fun _ _ m _ m' _ m'' ι j s s' _ _ => lift_map_ring_equiv_compat ex m m' m'' ι j s s'
    nat := fun _ _ _ m _ m' _ _ _ _ w v o _ => lift_compat_map_eq ex m m' w v o
    ord := fun _ m _ l f _ _ _ => prime_exponent_existence t cr m l (galois_equiv_iff.1 f)
    can := fun _ _ m _ _ _ _ l o h => lift_factorization_existence ex m l o (det_equals (e := e) ▸ h)
    epsilon_difference_divisibility := fun _ _ m _ _ => epsilon_difference_divisibility ex m
    hs := fun _ _ m φ _ _ _ _ l c u o => (exists_scaling_witness m c u o).elim fun _ z => det_equals (e := e) ▸ (lift_to_extended_index t cr).2 _ _ m _ _ ⟨_, _, c, u, z⟩ φ l
    exists_gamma_beta_factorization := fun _ m _ _ _ _ _ l f => exists_gamma_beta_factorization t cr m l vanishing_implies_first_zero trace_sequence (galois_equiv_iff.1 f)
    inr := fun M a m φ x l => by
      obtain ⟨-, b, m', j, s⟩ := e.F.tag_of M a m
      obtain ⟨ψ, h⟩ := lift_conjugation_existence j φ
      have l' := lift_conjugation_transfer j l h
      change ∃ g ∈ _, matrix_map_subtype e ((epsilon_lift a φ).map x) = _
      rw [(epsilon_lift_satisfies_predicate ex m l).is_lift_unique m ((epsilon_lift_satisfies_predicate ex m' l').pull m m' (RingHom.ext fun f => (h f).symm) s l)]
      exact exists_g_scalar_multiple t cr m' l' (x := x.comp j.toRingHom) ind inc }

end almost_complex_lattice_automorphic.teichmuller_lifting_and_ramification.N
