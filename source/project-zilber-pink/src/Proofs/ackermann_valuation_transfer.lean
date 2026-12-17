import Proofs.bounded_equivalence_classes
import Proofs.bounded_complex_properties_2

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace fast_growing_bounds_algebraic.K
open MvPolynomial tower_exp_and_integral_bounds P
variable {R d i j k l : ℕ} {s : Sc} {K α σ : Type} [Field K] [derivation_basis_structure K α]
theorem ackermann_lower_bound_bounded_complex_field_properties (x : ℕ) : 9 * x ≤ ack 5 x := by
  have := @Nat.lt_two_pow_self x
  refine le_trans ?_ ((ack_succ_right_le_ack_succ_left 3 _).trans (ack_succ_right_le_ack_succ_left 4 x))
  rw [ack_three, add_assoc, add_assoc, pow_add]; omega
def iterated_ack_right_bound (b : growth_param_conditions R) : Sc := ⟨(ack 5)^[2], R, (ack_mono_right 5).iterate 2,
  fun x b => ((sc_from_ack 1 b).le x b).trans (ack_mono_right 5 (lt_ack_right 5 x).le), b⟩
instance {b : growth_param_conditions R} : sc_reaches_class (iterated_ack_right_bound b) R 0 := ⟨le_rfl⟩
theorem iterated_ack_right_bound_bounded_by_A1 (b : growth_param_conditions R) (j : ℕ) (h : j ≤ 9999 := by omega) : (iterated_ack_right_bound b).tower_10_pow_100 j ≤ A 1 R := by
  have e : ∀ r c, ack 6 (r + c) = (ack 5)^[c] (ack 6 r) := fun r c => by
    induction c with
    | zero => rfl
    | succ c t => rw [Function.iterate_succ_apply', ← t, ← add_assoc, ack_succ_succ]
  have : 65536 ≤ R := b
  obtain ⟨r, rfl⟩ : ∃ r, R = r + 2 * j := ⟨R - 2 * j, by omega⟩
  exact ((congrFun (Function.iterate_mul _ 2 j) _).ge.trans ((ack_mono_right 5).iterate _
    ((show r + 2 * j ≤ 9 * r by omega).trans ((ackermann_lower_bound_bounded_complex_field_properties r).trans (ack_le_ack (by omega) le_rfl))))).trans_eq (e r _).symm
theorem valuation_transfer_to_ackermann_bound [CharZero K] {T : section_retraction_structure K} (ρ : ∀ w, arithmetical_definability.respects_quadratic_scaling (T.r w)) (c : ∀ w w', arithmetical_definability.Core (T.r w) (T.r w')) (b : growth_param_conditions R) : class_preserves_equivalence T (iterated_ack_right_bound b) :=
  ⟨fun _ β _ _ R o p q _ _ _ _ h => have : 65536 ≤ R := o
    arithmetical_definability.equivalence_extension ρ c (by omega) p q (equiv_monotone_scale h ((arithmetical_definability.ack_succ_iterate_lemma 4 _ R).trans (ack_mono_right 5
      ((show R + (7 * to_lex_ordering K β + 14) ≤ 9 * R by omega).trans (ackermann_lower_bound_bounded_complex_field_properties R)))))⟩
instance {b : growth_param_conditions R} : class_preserves_equivalence base_scale_factor (iterated_ack_right_bound b) := valuation_transfer_to_ackermann_bound (T := base_scale_factor) (fun _ => arithmetical_definability.relation_functional) (fun _ _ => arithmetical_definability.eq_relation_core_property) b
instance {b : growth_param_conditions R} : class_preserves_equivalence theta_series_sum_theta_series_lie_algebra (iterated_ack_right_bound b) := valuation_transfer_to_ackermann_bound (T := theta_series_sum_theta_series_lie_algebra) (fun _ => holds_free_lattice_evaluation.le_is_well_founded_or_something) (fun _ _ => right_divisibility.index_type_constructor) b
instance {b : growth_param_conditions R} : class_preserves_equivalence valuation_subring_relation (iterated_ack_right_bound b) := valuation_transfer_to_ackermann_bound (T := valuation_subring_relation) (fun w : {O : ValuationSubring ℂ // O ≠ ⊤} => NonnegMulHom.nat_literal_bound (v := w.1.valuation))
  (fun w w' : {O : ValuationSubring ℂ // O ≠ ⊤} => NonnegMulHom.index_type_constructor (NonnegMulHom.twisted_coeval_term w.2) (NonnegMulHom.twisted_coeval_term w'.2)) b
theorem ackermann_bound_index_leq_A1 (b : growth_param_conditions R) (n : ℕ) [h : sc_reaches_class (iterated_ack_right_bound b) n j] (l : j ≤ 9999 := by first | decide | omega) : n ≤ A 1 R := h.le.trans (iterated_ack_right_bound_bounded_by_A1 b j l)
theorem valuation_bound_implies_coverage (b : growth_param_conditions R) {T : section_retraction_structure K} {S : T.W → α → Prop} [h : class_bounded_equivalence T (iterated_ack_right_bound b) S j] (l : j ≤ 9999 := by first | decide | omega) :
    invariant_under_equivalence T (A 1 R) S := approx_relation_monotone_approximation_and_algebraic_transfer h.h (iterated_ack_right_bound_bounded_by_A1 b j l)
theorem bounded_polynomial_root_bound {φ : α × K → K} (h : hermitian_complex_structure K R φ) {a : α} {z : K} (e : φ (a, z) = 0) (n : ∃ t, φ (a, t) ≠ 0) : triangular_group_structure K R a z := fun _ =>
  (h ()).imp fun _ p => ⟨p.1, (p.2 _).symm.trans e, n.imp fun _ u v => u ((p.2 _).trans v)⟩

variable [Fintype σ] [DecidableEq σ]
abbrev monic_weighted_homogeneous_structure (σ : Type) (d : ℕ) := σ → Fin (d + 1)
def monomial_to_poly (m : monic_weighted_homogeneous_structure σ d) : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => m i
theorem multi_index_to_finsupp_injective : Function.Injective (monomial_to_poly : monic_weighted_homogeneous_structure σ d → _) := fun _ _ h => funext fun i => Fin.ext (DFunLike.congr_fun h i)
def perm_cond_apply (c : monic_weighted_homogeneous_structure σ d → K) : MvPolynomial σ K := ∑ m, monomial (monomial_to_poly m) (c m)
theorem mv_polynomial_eval_formula (x : σ → K) (c : monic_weighted_homogeneous_structure σ d → K) : eval x (perm_cond_apply c) = ∑ m, c m * ∏ i, x i ^ (m i).1 := by
  simp [perm_cond_apply, monomial_to_poly, eval_monomial, Finsupp.prod_fintype]
theorem mv_polynomial_coeff_extraction_bounded_complex_field_properties (c : monic_weighted_homogeneous_structure σ d → K) (m) : (perm_cond_apply c).coeff (monomial_to_poly m) = c m := by simp [perm_cond_apply, coeff_sum, coeff_monomial, multi_index_to_finsupp_injective.eq_iff]
theorem coeff_of_truncation_vanishes (c : monic_weighted_homogeneous_structure σ d → K) {μ} (h : μ ∉ Set.range (monomial_to_poly : monic_weighted_homogeneous_structure σ d → _)) : (perm_cond_apply c).coeff μ = 0 :=
  (coeff_sum _ _ _).trans (Finset.sum_eq_zero fun m _ => (coeff_monomial _ _ _).trans (if_neg fun e => h ⟨m, e⟩))
theorem truncation_inverse_of_bounded_degree {P : MvPolynomial σ K} (h : P.totalDegree ≤ d) : perm_cond_apply (fun m : monic_weighted_homogeneous_structure σ d => P.coeff (monomial_to_poly m)) = P := MvPolynomial.ext _ _ fun μ => by
  by_cases q : μ ∈ Set.range (monomial_to_poly : monic_weighted_homogeneous_structure σ d → _)
  · obtain ⟨m, rfl⟩ := q; exact mv_polynomial_coeff_extraction_bounded_complex_field_properties _ m
  · exact (coeff_of_truncation_vanishes _ q).trans (by_contra fun n => q ⟨fun i => ⟨μ i, Nat.lt_succ_of_le ((monomial_le_degreeOf i (mem_support_iff.2
      (Ne.symm n))).trans ((degreeOf_le_totalDegree P i).trans h))⟩, Finsupp.ext fun _ => rfl⟩)
theorem truncation_total_degree_bound (c : monic_weighted_homogeneous_structure σ d → K) : (perm_cond_apply c).totalDegree ≤ Fintype.card σ * d := totalDegree_finsetSum_le fun m _ =>
  (totalDegree_monomial_le _ _).trans ((Finsupp.sum_fintype _ _ fun _ => rfl).trans_le
    (Finset.sum_le_card_nsmul _ _ d fun i _ => Nat.le_of_lt_succ (m i).2))
theorem coefficients_bounded_implies_height_bound {c : monic_weighted_homogeneous_structure σ d → K} (h : ∀ m, vanishing_ideal_cone_geometry R (c m)) (l : Fintype.card σ * d ≤ R) : analytic_path_structure R (perm_cond_apply c) := ⟨(truncation_total_degree_bound c).trans l, fun μ => by
  by_cases q : μ ∈ Set.range (monomial_to_poly : monic_weighted_homogeneous_structure σ d → _)
  · obtain ⟨m, rfl⟩ := q; exact (mv_polynomial_coeff_extraction_bounded_complex_field_properties c m).symm ▸ h m
  · exact (coeff_of_truncation_vanishes c q).symm ▸ zero_bounded_tower_exp_and_integral_bounds (predicate_implies_R_at_least_one (h 0))⟩
instance transcendental_witness.perm_cond_apply {f : α → σ → K} {g : α → monic_weighted_homogeneous_structure σ d → K} [h : strong_transcendental_witness K s f i] [h' : strong_transcendental_witness K s g j] [sc_reaches_class s (Fintype.card σ) k] [sc_reaches_class s d l] :
    transcendental_witness K s (fun a => eval (f a) (perm_cond_apply (g a))) (max (max i j) (max k l) + 9) := by
  have := h.p; have := h'.p
  have : sc_reaches_class s (to_lex_ordering K α) i := ⟨h.p.c⟩
  exact transcendental_witness.congr_pred ⟨count_in_set s _ _, filter_add_step s _⟩ fun a => mv_polynomial_eval_formula _ _
theorem transcendental_witness.mv_polynomial_eval {P : MvPolynomial σ K} (p : analytic_path_structure R P) [sc_reaches_class s R j] [sc_reaches_class s (Fintype.card σ) k] (α : Type) [derivation_basis_structure K α] (f : α → σ → K) (i : ℕ)
    [h : strong_transcendental_witness K s f i] : transcendental_witness K s (fun a => eval (f a) P) (max i (max j k) + 9) := by
  have : sc_reaches_class s (to_lex_ordering K α) i := ⟨h.p.c⟩
  have : algebraic_element K s (fun m : monic_weighted_homogeneous_structure σ R => P.coeff (monomial_to_poly m)) j := ⟨fun m => denominator_monotone (p.2 _) (count_in_set s _ _)⟩
  have := transcendental_witness.perm_cond_apply (s := s) (f := f) (g := fun (_ : α) (m : monic_weighted_homogeneous_structure σ R) => P.coeff (monomial_to_poly m)) (j := max i j) (h' := ⟨transcendental_witness.const⟩)
  exact this.up.congr_pred fun a => by rw [truncation_inverse_of_bounded_degree p.1]
theorem single_generator_satisfies_condition (b : growth_param_conditions R) (n : Fintype.card σ ≤ R) {P Q : MvPolynomial σ K} (p : analytic_path_structure R P) (q : analytic_path_structure R Q) {x : σ → K} {z : K}
    (u : eval x Q ≠ 0) (e : z * eval x Q = eval x P) : triangular_group_structure K (A 1 R) x z := by
  have : sc_reaches_class (iterated_ack_right_bound b) (Fintype.card σ) 0 := ⟨n⟩
  have := transcendental_witness.mv_polynomial_eval (s := iterated_ack_right_bound b) p
  have := transcendental_witness.mv_polynomial_eval (s := iterated_ack_right_bound b) q
  exact bounded_polynomial_root_bound (φ := fun a : (σ → K) × K => a.2 * eval a.1 Q - eval a.1 P) (mono (filter_add_step (iterated_ack_right_bound b) 30) (iterated_ack_right_bound_bounded_by_A1 b 30)) (sub_eq_zero.2 e)
    ⟨z + 1, by rwa [← e, add_mul, one_mul, add_sub_cancel_left]⟩
theorem zero_locus_finiteness_bound (b : growth_param_conditions R) (n : Fintype.card σ ≤ R) {q : Ideal (MvPolynomial σ ℂ)} (h : q = Ideal.span {f ∈ q | analytic_path_structure R f}) :
    complex_invariance (A 1 R) fun x : σ → ℂ => x ∈ zeroLocus ℂ q := by
  have : sc_reaches_class (iterated_ack_right_bound b) (Fintype.card σ) 0 := ⟨n⟩
  intro _ x _ y e m
  rw [h, zeroLocus_span]
  intro f t
  obtain ⟨P, p, u⟩ := mono (transcendental_witness.mv_polynomial_eval (s := iterated_ack_right_bound b) t.2 _ id _).h (iterated_ack_right_bound_bounded_by_A1 b _ (by decide)) ()
  have := (e P 0 p (C_0 (σ := σ × Unit) (R := ℂ) ▸ constant_polynomial_valuation (zero_bounded_tower_exp_and_integral_bounds (predicate_implies_R_at_least_one (p.2 0))))).1 (((u x).symm.trans (m f t.1)).trans (map_zero _).symm)
  exact (u y).trans (this.trans (map_zero _))
end fast_growing_bounds_algebraic.K
