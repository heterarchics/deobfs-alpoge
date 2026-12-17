import Proofs.homogeneous_valuation_bounds
import Proofs.height_chain_counting
set_option autoImplicit false

namespace height_chain_conjectures.C
open E291425 MvPolynomial height_comparison_framework
noncomputable section

theorem iterate_homogeneous_map {R V : Type} [Field R] [MulAction R V] {F : V → V} {d : ℕ} (h : ∀ (c : R) x, F (c • x) = c ^ d • F x)
    (n : ℕ) (c : R) (x : V) : F^[n] (c • x) = c ^ d ^ n • F^[n] x := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, h, pow_succ, pow_mul]

section
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {P P' : valuation_ring_structure k 2}
theorem factorization_of_polynomial (G : hermitian_complex_structure k 2) : complex_structure_matrix G → ∃ (r : ℕ) (C : Fin r → valuation_ring_structure k 2), ∑ i, (C i).e ≤ G.totalDegree ∧
    (∀ i, (C i).H ∣ G) ∧ (∀ Q, Prime Q → Q ∣ G → ∃ i, Q ∣ (C i).H) ∧ ∀ i j, (C i).H ∣ (C j).H → i = j := by
  induction G using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact fun h => absurd rfl h.1
  | h₂ x hx => exact fun _ => ⟨0, Fin.elim0, Nat.zero_le _, (·.elim0),
      fun Q a b => absurd (isUnit_of_dvd_unit b hx) a.not_isUnit, (·.elim0)⟩
  | h₃ a p ha hp ih =>
    intro h
    obtain ⟨r, C, h1, h2, h3, h4⟩ := ih (h.val_aeval_dvd (dvd_mul_left _ _))
    rw [totalDegree_mul_of_isDomain hp.ne_zero ha]
    by_cases e : p ∣ a
    · exact ⟨r, C, by omega, fun i => (h2 i).mul_left p,
        fun Q s t => h3 Q s ((s.dvd_or_dvd t).elim (·.trans e) id), h4⟩
    obtain ⟨P, h5⟩ := alg_hom_lift_int (h.val_aeval_dvd (dvd_mul_right _ _)) hp
    have n : ∀ i, ¬ P.H ∣ (C i).H := fun i s => e ((h5.symm.dvd.trans s).trans (h2 i))
    refine ⟨r + 1, Fin.cons P C, ?_, Fin.cases (h5.dvd.mul_right a) fun i => (h2 i).mul_left p, fun Q s t =>
      (s.dvd_or_dvd t).elim (fun u => ⟨0, u.trans h5.symm.dvd⟩) fun u => (h3 Q s u).elim fun i v => ⟨i.succ, v⟩,
      Fin.cases (Fin.cases (fun _ => rfl) fun j s => absurd s (n j)) fun i => Fin.cases
        (fun s => absurd (((C i).minimal_poly_prime.associated_of_dvd P.minimal_poly_prime s).symm.dvd) (n i))
        fun j s => congrArg _ (h4 i j s)⟩
    rw [Fin.sum_univ_succ]
    exact add_le_add (totalDegree_le_of_dvd_of_isDomain h5.dvd hp.ne_zero) h1
theorem aeval_vanishes_on_large_set {A : hermitian_complex_structure k 2} {r : ℕ} (hA : A.IsHomogeneous r) (S : Finset (surjective_valuation_structure k P.Φ)) (h : r * P.e < S.card)
    (hS : ∀ v ∈ S, ∃ x, v.special_inverse_set P.y x ∧ eval x A = 0) : aeval P.y A = 0 := by_contra fun n => h.not_ge (by
  have := cardinality_bound_by_height hA n S fun v ratio_le_sum_cross => (hS v ratio_le_sum_cross).elim fun x s => (s.1.valuation_pull_scaled hA).2 s.2
  rw [← P.frechet_deriv_expansion] at this
  exact_mod_cast this)
theorem distinct_heights_nonvanishing {ι : Type} (t : Finset ι) (C : ι → valuation_ring_structure k 2) (h : ∀ i ∈ t, ∀ j ∈ t, (C i).H ∣ (C j).H → i = j)
    {G : hermitian_complex_structure k 2} (hG : complex_structure_matrix G) (lt : G.totalDegree < t.card) : ∃ i ∈ t, aeval (C i).y G ≠ 0 := by
  by_contra n
  have h1 := totalDegree_le_of_dvd_of_isDomain (Finset.prod_dvd_of_isRelPrime (t := t) (s := fun i => (C i).H)
    (fun i a j b e => (C i).minimal_poly_prime.irreducible.isRelPrime_iff_not_dvd.2 fun s => e (h i a j b s))
    fun i a => ((C i).aeval_pull_iff hG.2).1 (by_contra fun s => n ⟨i, a, s⟩)) hG.1
  rw [(IsHomogeneous.prod t _ (fun i => (C i).e) fun i _ => (C i).minimal_poly_irreducible.2).totalDegree
    (Finset.prod_ne_zero_iff.2 fun i _ => (C i).minimal_poly_irreducible.1)] at h1
  have h2 := Finset.card_nsmul_le_sum t (fun i => (C i).e) 1 fun i _ => (C i).polynomial_e_positive
  rw [smul_eq_mul] at h2
  omega
theorem main_comparison {g : E291425.homogeneous_injective_system k 2} (o : Over g P' P) (n' : ¬ no_valuation_minus_one P') (n : ¬ no_valuation_minus_one P) {U : Finset (surjective_valuation_structure k P.Φ)} (hU : U.card = 3)
    {G : hermitian_complex_structure k 2} {r : ℕ} (hG : G.IsHomogeneous r) (h0 : aeval P'.y G ≠ 0)
    (h : ∀ v, project_x o.φ v ∈ U → v.divisibility_at_point P'.y G 1) : rank_in_subset o.φ ≤ r * P'.e := by
  classical
  have h1 := valuation_conductor_inequality o.φ (U.biUnion (lead_from_matrix o.φ))
  have h2 := cardinality_bound_by_height hG h0 (U.biUnion (lead_from_matrix o.φ)) fun v ratio_le_sum_cross => h v (by simpa using ratio_le_sum_cross)
  rw [Finset.sum_sub_distrib, ← Nat.cast_sum, Finset.sum_biUnion fun a _ b _ e => Finset.disjoint_left.2 fun v s t =>
    e ((primes_fiber_membership_iff.1 s).symm.trans (primes_fiber_membership_iff.1 t)), chi_double_is_one n, chi_double_is_one n'] at h1
  simp only [sum_reindex_interval_to_range, Finset.sum_const, hU, smul_eq_mul, nsmul_one] at h1
  rw [← P'.frechet_deriv_expansion, ← Nat.cast_mul] at h2
  omega
theorem nondegenerate_preserved_under_morphism {g : E291425.homogeneous_injective_system k 2} (o : Over g P' P) (n : no_valuation_minus_one P) : no_valuation_minus_one P' := fun O a r e => by
  obtain ⟨z, hz⟩ := existence_of_special_element_valuation_homogeneous_polynomials_3 P (project_x o.φ O)
  have := (hensel_derivative_val_one_factorization o.φ ⟨r, by omega, fun _ _ _ => by omega⟩ hz).1
  have := hz.neg
  exact n _ z hz.reg (by omega)
variable (g : E291425.homogeneous_injective_system k 2) (b : ℕ)
def bounded_poly_property (x : Fin 3 → k) : Prop := ∃ G : hermitian_complex_structure k 2, complex_structure_matrix G ∧ G.totalDegree ≤ b ∧
  ∀ y, y ≠ 0 → (∃ (m n : ℕ) (c : k), g.primrec_fst_of_tuple^[m] y = c • g.primrec_fst_of_tuple^[n] x) → eval y G = 0
def bad_set (P : valuation_ring_structure k 2) : Set (surjective_valuation_structure k P.Φ) := {v | ∃ x, v.special_inverse_set P.y x ∧ bounded_poly_property g b x}
variable {g b}
omit [IsAlgClosed k] [CharZero k] in
theorem bad_point_orbit_invariant {a : k} (a0 : a ≠ 0) (r : ℕ) (x : Fin 3 → k) : bounded_poly_property g b (a • g.primrec_fst_of_tuple^[r] x) ↔ bounded_poly_property g b x := by
  refine exists_congr fun G => and_congr_right' (and_congr_right' (forall₂_congr fun y _ => imp_congr_left
    ⟨fun ⟨m, n, c, e⟩ => ⟨m, n + r, _, by rw [e, iterate_homogeneous_map g.lin_map_smul, smul_smul, Function.iterate_add_apply]⟩,
      fun ⟨m, n, c, e⟩ => ⟨r + m, n, c ^ g.d ^ r * (a ^ g.d ^ n)⁻¹, ?_⟩⟩))
  rw [Function.iterate_add_apply, e, iterate_homogeneous_map g.lin_map_smul, iterate_homogeneous_map g.lin_map_smul, mul_smul,
    inv_smul_smul₀ (pow_ne_zero _ a0), ← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm r]
theorem bad_set_morphism_equiv {g' : E291425.homogeneous_injective_system k 2} {r : ℕ} (h : ∀ x : Fin 3 → k, g'.primrec_fst_of_tuple x = g.primrec_fst_of_tuple^[r] x) (o : Over g' P' P)
    (v : surjective_valuation_structure k P'.Φ) : v ∈ bad_set g b P' ↔ project_x o.φ v ∈ bad_set g b P := by
  refine ⟨fun ⟨x, s, t⟩ => ⟨_, o.sequence_term s, by rw [h, ← one_smul k (_^[r] x)]; exact (bad_point_orbit_invariant one_ne_zero r x).2 t⟩,
    fun ⟨x', s, t⟩ => ?_⟩
  obtain ⟨x, hx⟩ := v.kernel_nonempty P'.generating_tuple_nonzero
  obtain ⟨c, rfl⟩ := (o.sequence_term hx).unique_2 s
  exact ⟨x, hx, (bad_point_orbit_invariant (left_ne_zero_of_smul s.1) r x).1 (h x ▸ t)⟩
end

variable {K : Type} [Field K] [NumberField K] {δ : ℕ} (f : rigid_polynomial_system K δ) (δ0 : 0 < δ)
omit [NumberField K] in
theorem pre_smul_commutes {a : K} (a0 : a ≠ 0) {p : Fin 3 → K} (h : f.exterior_clifford_module_structure p) : f.exterior_clifford_module_structure (a • p) := by
  obtain ⟨m, n, c, lt, e⟩ := h
  have s := iterate_homogeneous_map (F := f.H_det_one) fun (c : K) x => _root_.funext fun i => aeval_smul_homogeneous_valuation_ring_hom_properties_8 (f.hom i) c x
  exact ⟨m, n, c * a ^ δ ^ n * (a ^ δ ^ m)⁻¹, lt, by
    rw [s, s, e, mul_smul, inv_smul_smul₀ (pow_ne_zero _ a0), smul_smul, mul_comm]⟩
omit [NumberField K] in
theorem finite_specialization_closure (S : Finset (place_type_measure_minkowski_constructions K)) (h : ∀ p ∈ S, f.exterior_clifford_module_structure p.rep) : ∃ Z : Set (place_type_measure_minkowski_constructions K), Z.Finite ∧ (∀ p ∈ S, p ∈ Z) ∧
    Set.MapsTo (bounded_degree_evaluation_transfer f) Z Z ∧ ∀ p ∈ Z, f.exterior_clifford_module_structure p.rep := by
  have h1 : (⋃ p ∈ S, Set.range fun n => (bounded_degree_evaluation_transfer f)^[n] p).Finite := S.finite_toSet.biUnion fun p hp => by
    obtain ⟨m, n, c, lt, e⟩ := h p hp
    obtain ⟨a, a0, e1⟩ := subexponential_growth_iterate f p m
    obtain ⟨a', -, e2⟩ := subexponential_growth_iterate f p n
    have phi_preserves_sum_condition : (bounded_degree_evaluation_transfer f)^[n] p = (bounded_degree_evaluation_transfer f)^[m] p := by
      rw [← ((bounded_degree_evaluation_transfer f)^[n] p).mk_rep, ← ((bounded_degree_evaluation_transfer f)^[m] p).mk_rep, Projectivization.mk_eq_mk_iff']
      exact ⟨a' * c * a⁻¹, by rw [e1, e2, e, mul_smul, inv_smul_smul₀ a0, mul_smul]⟩
    refine ((Set.finite_lt_nat n).image fun j => (bounded_degree_evaluation_transfer f)^[j] p).subset (Set.range_subset_iff.2 fun j => ?_)
    induction j using Nat.strong_induction_on with
    | h j ih =>
      rcases lt_or_ge j n with s | s
      · exact ⟨j, s, rfl⟩
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' s
        rw [Function.iterate_add_apply, phi_preserves_sum_condition, ← Function.iterate_add_apply]
        exact ih _ (by omega)
  have h2 : Set.MapsTo (bounded_degree_evaluation_transfer f) (⋃ p ∈ S, Set.range fun n => (bounded_degree_evaluation_transfer f)^[n] p) (⋃ p ∈ S, Set.range fun n => (bounded_degree_evaluation_transfer f)^[n] p) := by
    intro q hq
    obtain ⟨p, hp, m, rfl⟩ := Set.mem_iUnion₂.1 hq
    exact Set.mem_biUnion hp ⟨m + 1, Function.iterate_succ_apply' _ _ _⟩
  refine ⟨_, h1, fun p hp => Set.mem_biUnion hp ⟨0, rfl⟩, h2, fun p hp => ?_⟩
  obtain ⟨m, n, lt, e⟩ := h1.exists_lt_map_eq_of_forall_mem fun n => h2.iterate n hp
  obtain ⟨a, -, e1⟩ := subexponential_growth_iterate f p m
  obtain ⟨a', a0, e2⟩ := subexponential_growth_iterate f p n
  exact ⟨m, n, a'⁻¹ * a, lt, by rw [mul_smul, ← e1, e, e2, inv_smul_smul₀ a0]⟩

structure smooth_nonvanishing_theta_structure (D : ℕ) where
  r : ℕ
  C : Fin r → valuation_ring_structure (alg_closure K) 2
  X : ∀ i, Finset (surjective_valuation_structure (alg_closure K) (C i).Φ)
  le : ∀ i, (C i).e ≤ D
  ne : ∀ i j, (C i).H ∣ (C j).H → i = j
  pre : ∀ i, ∀ v ∈ X i, stabilizer_of_fixed_point (C i) v ∧ ∃ p, f.exterior_clifford_module_structure p ∧ v.special_inverse_set (C i).y (up p)
  rel_iff_char_equiv : ∀ i, δ * D * D < (X i).card → is_eigenform_under_fixing_subgroup (C i)
  iterate_99 : Fin r → Fin r
  fiber_over_set : ∀ i, δ * D * D < (X i).card → ∃ o : Over (d_minus f δ0) (C i) (C (iterate_99 i)), ∀ v ∈ X i, project_x o.φ v ∈ X (iterate_99 i)

theorem descent_existence {D M : ℕ} (S : Finset (place_type_measure_minkowski_constructions K)) (hG : ¬ field_data D {x : finsupp_zmod_p K 2 | x ≠ 0 ∧ f.exterior_clifford_module_structure x})
    (hS : ∀ p ∈ S, f.exterior_clifford_module_structure p.rep) (hc : D * (M + (D ^ 2 + 1)) < S.card) : ∃ F : smooth_nonvanishing_theta_structure f δ0 D, ∃ i, M < (F.X i).card := by
  classical
  obtain ⟨Z, term_one_x, total_scale, power_p_minus_one_in_closure, convexity_bound_2⟩ := finite_specialization_closure f S hS
  obtain ⟨G, m, g_at_base, g1, g2, eta2_over_eta3_cubed⟩ := not_not.1 hG
  obtain ⟨analytic_zeta_polynomial_dependence_result, integer_null_vector_existence_result⟩ := complex_structure_matrix.is_nonzero_homogeneous_intro (g1.map (algebraMap K (alg_closure K)))
    ((map_ne_zero_iff _ (map_injective _ (algebraMap K (alg_closure K)).injective)).2 g_at_base)
  have auxiliary_lie_divisor_coefficient_bound : ∀ p ∈ Z, aeval (up p.rep) (map (algebraMap K (alg_closure K)) G) = 0 := fun p hp => (eval_map_algebra_map_commutes _ _).trans (by
    rw [show eval p.rep G = 0 from by_contra (eta2_over_eta3_cubed _ ⟨p.rep_nonzero, convexity_bound_2 p hp⟩), map_zero])
  obtain ⟨r, C, c1, -, c2, matrix_divisibility_implies_subspace_preservation⟩ := factorization_of_polynomial _ analytic_zeta_polynomial_dependence_result
  generalize map (algebraMap K (alg_closure K)) G = G at analytic_zeta_polynomial_dependence_result integer_null_vector_existence_result auxiliary_lie_divisor_coefficient_bound c1 c2
  have four_element_fin_vector : ∀ {L : Type} [Field L] [Algebra (alg_closure K) L] (y : Fin 3 → L), aeval y G = 0 → ∃ i, aeval y (C i).H = 0 :=
    fun y e => by
      obtain ⟨Q, a, b, c⟩ := trdeg_quotient_chain_inequality y G analytic_zeta_polynomial_dependence_result.1 e
      exact (c2 Q a b).imp fun i ⟨R, s⟩ => by rw [s, map_mul, c, zero_mul]
  have scaled_product_param : ∀ i, (C i).e ≤ D := fun i =>
    (Finset.single_le_sum (f := fun i => (C i).e) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (by omega)
  have tower_hom_jacobian_product : r ≤ D := by
    have := Finset.card_nsmul_le_sum Finset.univ (fun i => (C i).e) 1 fun i _ => (C i).polynomial_e_positive
    rw [Finset.card_fin, smul_eq_mul, mul_one] at this
    omega
  obtain ⟨X, hX⟩ : ∃ X : ∀ i, Finset (surjective_valuation_structure (alg_closure K) (C i).Φ), ∀ i v, v ∈ X i ↔ ∃ p ∈ Z, tale_point_data (C i) v p :=
    ⟨fun i => ((term_one_x.biUnion fun p _ => valuation_finite_set (C i) (up p.rep)).subset (t := {v | ∃ p ∈ Z, tale_point_data (C i) v p})
      fun v ⟨p, a, b⟩ => Set.mem_biUnion a b.2).toFinset, fun i v => Set.Finite.mem_toFinset _⟩
  have rel_iff_char_equiv : ∀ i, δ * D * D < (X i).card → is_eigenform_under_fixing_subgroup (C i) := fun i h σ => by
    obtain ⟨τ, a, b⟩ := hom (C i) ((algebraMap _ (C i).Φ).comp (σ : alg_closure K →+* alg_closure K)) (C i).y (by
      rw [← eval₂_map]
      refine aeval_vanishes_on_large_set ((C i).minimal_poly_irreducible.2.map _) (X i) (lt_of_le_of_lt (Nat.mul_le_mul
        ((scaled_product_param i).trans (Nat.le_mul_of_pos_left D δ0)) (scaled_product_param i)) h) fun v ratio_le_sum_cross => ?_
      obtain ⟨p, -, -, ratio_le_sum_cross⟩ := (hX i v).1 ratio_le_sum_cross
      have h1 := (ratio_le_sum_cross.valuation_pull_scaled (C i).minimal_poly_irreducible.2).1 ((surjective_valuation_structure.valuation_pull_scaled (C i).minimal_poly_irreducible.2).2 (by
        rw [((C i).aeval_pull_iff (C i).minimal_poly_irreducible.2).2 dvd_rfl]; exact v.zero_all _))
      have h2 := MvPolynomial.map_eval (σ : alg_closure K →+* alg_closure K) (up p.rep) (C i).H
      rw [h1, map_zero, show (σ : alg_closure K →+* alg_closure K) ∘ up p.rep = up p.rep from _root_.funext fun i => σ.commutes _] at h2
      exact ⟨_, ratio_le_sum_cross, h2.symm⟩) fun c x => generators_not_proportional (C i) c fun j => σ (x j)
    exact ⟨τ, a, fun j => by rw [b, (C i).one, inv_one, one_mul]⟩
  have iterate_99 : ∀ i, ∃ j, δ * D * D < (X i).card → ∃ o : Over (d_minus f δ0) (C i) (C j), ∀ v ∈ X i, project_x o.φ v ∈ X j := by
    intro i
    by_cases h : δ * D * D < (X i).card
    swap
    · exact ⟨i, fun a => absurd a h⟩
    obtain ⟨j, pair_two_eq_add⟩ := four_element_fin_vector _ (((d_minus f δ0).pull_aeval_commute _ G).symm.trans (aeval_vanishes_on_large_set ((d_minus f δ0).pull_preserves_homogeneity analytic_zeta_polynomial_dependence_result.2) (X i)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left δ (integer_null_vector_existence_result.le.trans g2)) (scaled_product_param i)) h) fun v ratio_le_sum_cross => by
        obtain ⟨p, a, -, ratio_le_sum_cross⟩ := (hX i v).1 ratio_le_sum_cross
        obtain ⟨c, c0, e⟩ := lift_scalar_relation f δ0 p
        have pair_two_eq_add := auxiliary_lie_divisor_coefficient_bound _ (power_p_minus_one_in_closure a)
        rw [e, aeval_smul_homogeneous_valuation_ring_hom_properties_8 analytic_zeta_polynomial_dependence_result.2, mul_eq_zero_iff_left (pow_ne_zero _ c0)] at pair_two_eq_add
        exact ⟨_, ratio_le_sum_cross, ((d_minus f δ0).pull_aeval_commute _ G).trans pair_two_eq_add⟩))
    obtain ⟨o⟩ := j1_over_relation _ (((C i).aeval_pull_iff ((d_minus f δ0).pull_preserves_homogeneity (C j).minimal_poly_irreducible.2)).1
      (((d_minus f δ0).pull_aeval_commute _ _).trans pair_two_eq_add))
    refine ⟨j, fun _ => ⟨o, fun v ratio_le_sum_cross => ?_⟩⟩
    obtain ⟨p, a, b, s⟩ := (hX i v).1 ratio_le_sum_cross
    obtain ⟨c, c0, e⟩ := lift_scalar_relation f δ0 p
    exact (hX j _).2 ⟨_, power_p_minus_one_in_closure a, b.project_x (fun _ => ⟨_, rfl⟩) o (rel_iff_char_equiv i h), e ▸ valuation_scalar_multiple (o.sequence_term s) c0⟩
  choose iterate_99 fiber_over_set using iterate_99
  refine ⟨⟨r, C, X, scaled_product_param, matrix_divisibility_implies_subspace_preservation, fun i v ratio_le_sum_cross => let ⟨p, a, b⟩ := (hX i v).1 ratio_le_sum_cross; ⟨b.1, _, convexity_bound_2 p a, b.2⟩, rel_iff_char_equiv, iterate_99, fiber_over_set⟩, ?_⟩
  choose c v ratio_le_sum_cross using fun p : S => (four_element_fin_vector _ (auxiliary_lie_divisor_coefficient_bound _ (total_scale _ p.2))).imp fun i e => (C i).root_yields_valid_vector
    (fun e => p.1.rep_nonzero (_root_.funext fun j => (map_eq_zero _).1 (congrFun e j))) e
  obtain ⟨i, pair_two_eq_add⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card c (n := M + (D ^ 2 + 1)) (by
    rw [Fintype.card_fin, Fintype.card_coe]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ tower_hom_jacobian_product) hc)
  have pair_three_eq_mul := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter (c · = i)) fun p => ∃ w, tale_point_data (C i) w p.1
  have pair_four_eq_neg := cardinality_bound_for_separated_points (C i) ((Finset.univ.filter (c · = i)).filter fun p => ¬ ∃ w, tale_point_data (C i) w p.1)
    (fun p => up p.1.rep) (fun p q a e => Subtype.ext (cancel_integer_shift _ _ a e)) fun p hp => by
      obtain ⟨a, b⟩ := Finset.mem_filter.1 hp
      obtain rfl := (Finset.mem_filter.1 a).2
      by_contra e
      exact b ⟨v p, unique_valuation_extension_valuation_homogeneous_polynomials_3 (ratio_le_sum_cross p) fun w hw => by_contra fun n => e ⟨w, v p, n, hw, ratio_le_sum_cross p⟩, ratio_le_sum_cross p⟩
  have pair_five_eq_inv := Nat.pow_le_pow_left (scaled_product_param i) 2
  have bounded_isotropic_set_cardinality := Finset.card_le_card_of_forall_subsingleton (fun (p : S) w => tale_point_data (C i) w p.1)
    (s := (Finset.univ.filter (c · = i)).filter fun p => ∃ w, tale_point_data (C i) w p.1) (t := X i)
    (fun p hp => (Finset.mem_filter.1 hp).2.imp fun w s => ⟨(hX i w).2 ⟨_, total_scale _ p.2, s⟩, s⟩)
    fun w _ p a q b => Subtype.ext (a.2.eq b.2)
  exact ⟨i, show M < (X i).card by omega⟩

theorem vanishing_from_large_set {P : valuation_ring_structure (alg_closure K) 2} (d : is_eigenform_under_fixing_subgroup P) {S : Finset (surjective_valuation_structure (alg_closure K) P.Φ)} (hS : ∀ v ∈ S, stabilizer_of_fixed_point P v) {O} (hO : O ∈ S)
    {D n : ℕ} (le : P.e ≤ D) (h : (2 * D + 3) * D * (n + 1) + 1 < S.card) :
    ∃ x, FiniteDimAlgebraicClosure P O x ∧ field_data n (from_2 x (S : Set (surjective_valuation_structure (alg_closure K) P.Φ))) := by
  classical
  have pair_two_eq_add : (2 * P.e + 3) * P.e * (n + 1) < (S.erase O).card := by
    have := Finset.pred_card_le_card_erase (s := S) (a := O)
    have := Nat.mul_le_mul_right (n + 1) (Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left 2 le) 3) le)
    omega
  obtain ⟨w, hw⟩ := Finset.card_pos.1 (Nat.zero_lt_of_lt pair_two_eq_add)
  obtain ⟨x₀, l1, sum_type_cardinality_bound⟩ := valuation_log_sup P (Finset.ne_of_mem_erase hw)
  obtain ⟨x, H1_pi_plus_terms_le_exp_T, cp_log_q_times_H1_pi_le_q_times⟩ := coefficient_existence (hS O hO) l1 sum_type_cardinality_bound _ (Finset.notMem_erase _ _)
    (lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) pair_two_eq_add) fun w hw => hS w (Finset.mem_of_mem_erase hw)
  obtain ⟨V, counting_function_upper_bound_choice_cardinality_bounds, height_plus_one_le_two_pow_bit⟩ := H1_pi_plus_terms_le_exp_T.1.main_conclusion cp_log_q_times_H1_pi_le_q_times _ (Finset.notMem_erase _ _) pair_two_eq_add
  have bit_length_le_threshold : ∀ c ∈ V, ∃ a, algebraMap K _ a = c ∧ ![a, 1] ∈ from_2 x (S : Set (surjective_valuation_structure (alg_closure K) P.Φ)) := fun c hc => by
    obtain ⟨w, hw, e⟩ := height_plus_one_le_two_pow_bit c hc
    obtain ⟨a, rfl⟩ := H1_pi_plus_terms_le_exp_T.val d (hS w (Finset.mem_of_mem_erase hw)) e
    refine ⟨a, rfl, some a, ⟨w, Finset.mem_of_mem_erase hw, ?_⟩, rfl⟩
    convert valuation_pair_from_relation e
    exact _root_.funext (Fin.forall_fin_two.2 ⟨rfl, map_one _⟩)
  choose! a a1 a2 using bit_length_le_threshold
  refine ⟨x, H1_pi_plus_terms_le_exp_T, gen_witness_existence (V.image a) ?_ fun c hc => ?_⟩
  · rw [Finset.card_image_of_injOn (f := a) (s := V) fun c hc c' hc' e => by rw [← a1 c hc, e, a1 c' hc']]
    omega
  · obtain ⟨c', hc', rfl⟩ := Finset.mem_image.1 hc
    exact a2 c' hc'

end
end height_chain_conjectures.C
