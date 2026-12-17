import Proofs.fast_growing_iterate_bounds
import Proofs.poly_coefficient_norms
import Proofs.monomial_adjoin_degree
import Proofs.trace_valuation_adjoin
import Proofs.algebraic_independence_inversion
import Proofs.transcendence_valuation_subring

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.reduction_axioms

open MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding
open MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding

namespace smooth_cutoff_inverse

theorem coeff_natAbs_le_pow_height {g : ℕ} (A : MvPolynomial Empty ℤ) (hA : bounded_height_number_field_structure g A) :
    (A.coeff 0).natAbs ≤ 2 ^ g := by
  by_cases h0 : A.coeff 0 = 0
  · simp [h0]
  · have hm : (0 : Empty →₀ ℕ) ∈ A.support := by simpa [MvPolynomial.mem_support_iff] using h0
    exact le_trans (Finset.single_le_sum (f := fun a => (A.coeff a).natAbs)
      (fun _ _ => Nat.zero_le _) hm) hA.2

theorem aeval_empty_mv_poly {K : Type} [CommRing K] (w : Empty → K) (A : MvPolynomial Empty ℤ) :
    aeval w A = ((A.coeff 0 : ℤ) : K) := by
  conv_lhs => rw [MvPolynomial.eq_C_of_isEmpty A]
  simp

theorem gen_eq_rat_closure {K : Type} [Field K] [CharZero K] (x : K) (c : Empty → K) (hx : x ∈ gen c) :
    ∃ q : ℚ, (q : K) = x := by
  have : gen c = ⊥ := by
    simp only [gen, Set.range_eq_empty]
    exact IntermediateField.adjoin_empty ℚ K
  rw [this, IntermediateField.mem_bot] at hx
  obtain ⟨q, rfl⟩ := hx
  exact ⟨q, (eq_ratCast _ q).symm⟩

theorem rat_mem_gen_empty {K : Type} [Field K] [CharZero K] (c : Empty → K) (q : ℚ) :
    (q : K) ∈ gen c := by
  have := (gen c).algebraMap_mem q
  rwa [eq_ratCast] at this

theorem approx_rational_denominator_bound {G : ℕ → ℕ} (hQ : has_nat_size.Quot G) (E : alg_indep_data_algebraic_independence_bounding) (g : ℕ) (hτ : Fintype.card E.τ ≤ g)
    (q : ℚ) (hq : bounded_dependence_with_constant g E.y (q : E.K)) : ∃ α β : ℤ, β ≠ 0 ∧ α.natAbs ≤ 2 ^ G g ∧
      β.natAbs ≤ 2 ^ G g ∧ (β : ℚ) * q = α := by
  have hF : E.good_tuple_structure_truncated_gauge_approximation g (fun e : Empty => (e.elim : E.K)) := ⟨hτ, by simp, fun e => e.elim⟩
  obtain ⟨A, B, hA, hB, hB0, hAB⟩ := hQ E g Empty _ _ hF hq (rat_mem_gen_empty _ q)
  refine ⟨A.coeff 0, B.coeff 0, ?_, coeff_natAbs_le_pow_height A hA, coeff_natAbs_le_pow_height B hB, ?_⟩
  · intro h; apply hB0; rw [aeval_empty_mv_poly, h]; simp
  · rw [aeval_empty_mv_poly, aeval_empty_mv_poly] at hAB
    apply (Rat.cast_injective (α := E.K))
    push_cast
    exact hAB

end smooth_cutoff_inverse

namespace smooth_cutoff_inverse

theorem product_natAbs_bound {ι : Type} (s : Finset ι) (f : ι → ℤ) (M : ℕ) (hf : ∀ j, (f j).natAbs ≤ M) :
    (∏ j ∈ s, f j).natAbs ≤ M ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Int.natAbs_mul, pow_succ, mul_comm]
    exact Nat.mul_le_mul ih (hf a)

theorem integer_relation_lift {G : ℕ → ℕ} (hG : ∀ b, b ≤ G b) (hS : has_nat_size.Span G) (hQ : has_nat_size.Quot G)
    (E : alg_indep_data_algebraic_independence_bounding) (g N : ℕ) (r : Fin N → E.K) (l₀ : Fin N) (hr1 : r l₀ = 1)
    (hτ : Fintype.card E.τ ≤ g) (hN : N ≤ g) (hr : ∀ i, bounded_dependence_with_constant g E.y (r i)) :
    ∃ a : Fin N → ℤ, a ≠ 0 ∧ (∀ i, (a i).natAbs ≤ 2 ^ (G (G g) * N)) ∧
      ∀ c : Fin N → ℚ, ∑ i, (c i : E.K) * r i = 0 → ∑ i, c i * (a i : ℚ) = 0 := by
  classical
  have h1 : LinearIndepOn ℚ id ({1} : Set E.K) :=
    LinearIndepOn.singleton' (fun q hq => by simpa [Algebra.smul_def, eq_ratCast] using hq)
  obtain ⟨b, hbt, h1b, h_deformation, hli⟩ := exists_linearIndepOn_id_extension h1
    (Set.singleton_subset_iff.2 ⟨l₀, hr1⟩ : ({1} : Set E.K) ⊆ Set.range r)
  let _ : Fintype b := ((Set.finite_range r).subset hbt).fintype
  have h_ring_extension : LinearIndependent ℚ (fun t : b => (t : E.K)) := hli
  have hb : ∀ t : b, ∃ i, r i = t := fun t => hbt t.2
  choose ib hib using hb
  have hcard : Fintype.card b ≤ N := by
    have := Fintype.card_le_of_injective ib (fun s t h => Subtype.ext (by rw [← hib s, ← hib t, h]))
    simpa using this
  have h_normalized_ratio : E.good_tuple_structure_truncated_gauge_approximation g (fun t : b => (t : E.K)) :=
    ⟨hτ, hcard.trans hN, fun t => by show bounded_dependence_with_constant g E.y (t : E.K); rw [← hib t]; exact hr _⟩
  have hFc : E.good_tuple_structure_truncated_gauge_approximation g (fun e : Empty => (e.elim : E.K)) := ⟨hτ, by simp, fun e => e.elim⟩
  have h_deg : ∀ i, ∃ q : b → ℚ, (∀ t, bounded_dependence_with_constant (G g) E.y (q t : E.K)) ∧
      r i = ∑ t, (q t : E.K) * t := by
    intro i
    have hmem : r i ∈ Submodule.span (gen fun e : Empty => (e.elim : E.K))
        (Set.range fun t : b => (t : E.K)) := by
      rw [Subtype.range_coe]
      exact Submodule.span_le_restrictScalars ℚ _ _ (h_deformation ⟨i, rfl⟩)
    obtain ⟨a, ha, hx⟩ := hS E g Empty (↥b) _ _ (r i) hFc h_normalized_ratio (hr i) hmem
    choose q hq using fun t => gen_eq_rat_closure (a t) _ (ha t).1
    refine ⟨q, fun t => by rw [hq]; exact (ha t).2, ?_⟩
    rw [hx]; simp [hq]
  choose q hqs hqr using h_deg
  let t₀ : b := ⟨1, h1b rfl⟩
  have key : ∀ c : Fin N → ℚ, ∑ i, (c i : E.K) * r i = 0 → ∑ i, c i * q i t₀ = 0 := by
    intro c hc
    have : ∑ t : b, (∑ i, c i * q i t) • (t : E.K) = 0 := by
      rw [← hc]
      simp only [Algebra.smul_def, eq_ratCast, Rat.cast_sum, Rat.cast_mul, Finset.sum_mul]
      conv_rhs => arg 2; ext i; rw [hqr i, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => by ring
    exact Fintype.linearIndependent_iff.1 h_ring_extension _ this t₀
  have integral_valued_implies_bounded_denominator : q l₀ t₀ = 1 := by
    have : ∑ t : b, (q l₀ t - if t = t₀ then 1 else 0) • (t : E.K) = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [sub_eq_zero]
      rw [show ((t₀ : b) : E.K) = r l₀ from hr1.symm, hqr l₀]
      simp [Algebra.smul_def, eq_ratCast]
    have := Fintype.linearIndependent_iff.1 h_ring_extension _ this t₀
    simpa [sub_eq_zero] using this
  choose α β hβ hα h_bounded_height_9 hαβ using fun i =>
    approx_rational_denominator_bound hQ E (G g) (hτ.trans (hG g)) (q i t₀) (hqs i t₀)
  have hcast : ∀ i, ((α i * ∏ j ∈ Finset.univ.erase i, β j : ℤ) : ℚ) =
      q i t₀ * ∏ j, (β j : ℚ) := by
    intro i
    rw [← Finset.mul_prod_erase Finset.univ (fun j => (β j : ℚ)) (Finset.mem_univ i), ← mul_assoc,
      mul_comm (q i t₀), hαβ i]
    push_cast; ring
  refine ⟨fun i => α i * ∏ j ∈ Finset.univ.erase i, β j, ?_, ?_, ?_⟩
  · intro h
    have := congrArg (fun f => ((f l₀ : ℤ) : ℚ)) h
    simp only [Pi.zero_apply, Int.cast_zero] at this
    rw [hcast, integral_valued_implies_bounded_denominator, one_mul] at this
    exact Finset.prod_ne_zero_iff.2 (fun j _ => by exact_mod_cast hβ j) this
  · intro i
    have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (fun h => by subst h; exact l₀.elim0)
    rw [Int.natAbs_mul]
    calc (α i).natAbs * (∏ j ∈ Finset.univ.erase i, β j).natAbs
        ≤ 2 ^ G (G g) * (2 ^ G (G g)) ^ (Finset.univ.erase i).card :=
          Nat.mul_le_mul (hα i) (product_natAbs_bound _ _ _ h_bounded_height_9)
      _ = 2 ^ (G (G g) * N) := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
            ← pow_succ', ← pow_mul, Nat.sub_add_cancel hN1]
  · intro c hc
    have h0 := key c hc
    have : ∑ i, c i * ((α i * ∏ j ∈ Finset.univ.erase i, β j : ℤ) : ℚ) =
        (∑ i, c i * q i t₀) * ∏ j, (β j : ℚ) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by rw [hcast, mul_assoc]
    rw [this, h0, zero_mul]

end smooth_cutoff_inverse

namespace smooth_cutoff_inverse

section
variable {K : Type} [Field K] [CharZero K] (O : ValuationSubring K)

def rat_algebra_map_to_subring (hO : ∀ q : ℚ, (q : K) ∈ O) : ℚ →+* O :=
  (algebraMap ℚ K).codRestrict O (fun q => by simpa [eq_ratCast] using hO q)

theorem residue_field_char_zero_rational_approximation_integer_relations (hO : ∀ q : ℚ, (q : K) ∈ O) : CharZero (IsLocalRing.ResidueField O) := by
  have hf := ((IsLocalRing.residue O).comp (rat_algebra_map_to_subring O hO)).injective
  exact (RingHom.charZero_iff hf).1 inferInstance

omit [CharZero K] in
theorem residue_commutes_aeval {σ : Type} (w : σ → O) (P : MvPolynomial σ ℤ) :
    IsLocalRing.residue O (aeval w P) = aeval (fun i => IsLocalRing.residue O (w i)) P := by
  have e : (IsLocalRing.residue O).comp (aeval (R := ℤ) w).toRingHom =
      (aeval (R := ℤ) (fun i => IsLocalRing.residue O (w i))).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro i; simp
  exact RingHom.congr_fun e P

theorem trailing_coeff_nonzero_mod_maximal {σ : Type} (π : O) (pi_ne_zero_2 : π ≠ 0) (hπ : π ∈ IsLocalRing.maximalIdeal O)
    (w : σ → O) (H : MvPolynomial (Option σ) ℤ) (hH : H ≠ 0)
    (h : aeval (fun o => o.elim π w) H = 0) :
    (optionEquivLeft ℤ σ H).trailingCoeff ≠ 0 ∧
      aeval (fun i => IsLocalRing.residue O (w i)) (optionEquivLeft ℤ σ H).trailingCoeff = 0 := by
  set Q := optionEquivLeft ℤ σ H with hQ
  have h_log_height_nonneg_2 : Q ≠ 0 := by
    intro h0; apply hH; apply (optionEquivLeft ℤ σ).injective; rw [← hQ, h0, map_zero]
  refine ⟨Polynomial.trailingCoeff_nonzero_iff_nonzero.2 h_log_height_nonneg_2, ?_⟩
  have heval : aeval (fun o => o.elim π w) H = Q.eval₂ (aeval (R := ℤ) w).toRingHom π := by
    have : (aeval (fun o : Option σ => o.elim π w)).toRingHom =
        (Polynomial.eval₂RingHom (aeval (R := ℤ) w).toRingHom π).comp
          (optionEquivLeft ℤ σ).toRingEquiv.toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp
      · intro o; cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
    exact RingHom.congr_fun this H
  set f := (aeval (R := ℤ) w).toRingHom
  set drop_first_var_aeval := Q.natTrailingDegree
  have hsum : ∑ k ∈ Q.support, f (Q.coeff k) * π ^ (k - drop_first_var_aeval) = 0 := by
    have h2 : (∑ k ∈ Q.support, f (Q.coeff k) * π ^ (k - drop_first_var_aeval)) * π ^ drop_first_var_aeval = 0 := by
      rw [Finset.sum_mul, ← h, heval, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [mul_assoc, ← pow_add,
        Nat.sub_add_cancel (Polynomial.natTrailingDegree_le_of_mem_supp k hk)]
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact h3
    · exact absurd h3 (pow_ne_zero drop_first_var_aeval pi_ne_zero_2)
  have hres := congrArg (IsLocalRing.residue O) hsum
  rw [map_sum, map_zero, Finset.sum_eq_single drop_first_var_aeval] at hres
  · rw [map_mul, map_pow, Nat.sub_self, pow_zero, mul_one] at hres
    rw [← residue_commutes_aeval]
    exact hres
  · intro k hk kernel_nonzero
    have := Polynomial.natTrailingDegree_le_of_mem_supp k hk
    rw [map_mul, map_pow, (IsLocalRing.residue_eq_zero_iff π).2 hπ, zero_pow (by omega), mul_zero]
  · intro h; exact absurd (Polynomial.natTrailingDegree_mem_support_of_nonzero h_log_height_nonneg_2) h

theorem independent_elements_valuation_one (hO : ∀ q : ℚ, (q : K) ∈ O) {m : ℕ} (z : Fin m → K) (hz : ∀ i, z i ∈ O)
    (hind : ∀ P : MvPolynomial (Fin m) ℚ, P ≠ 0 → O.valuation (aeval z P) = 1) :
    letI := residue_field_char_zero_rational_approximation_integer_relations O hO
    AlgebraicIndependent ℚ (fun i => IsLocalRing.residue O ⟨z i, hz i⟩) := by
  letI := residue_field_char_zero_rational_approximation_integer_relations O hO
  set ψ : MvPolynomial (Fin m) ℚ →+* O := eval₂Hom (rat_algebra_map_to_subring O hO) (fun i => ⟨z i, hz i⟩)
  have h1 : ∀ P, ((ψ P : O) : K) = aeval z P := by
    intro P
    have e : O.subtype.comp ψ = (aeval z).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [ψ, rat_algebra_map_to_subring, eq_ratCast]
      · intro i; simp [ψ]
    exact RingHom.congr_fun e P
  have h2 : ∀ P, IsLocalRing.residue O (ψ P) =
      aeval (fun i => IsLocalRing.residue O ⟨z i, hz i⟩) P := by
    intro P
    have e : (IsLocalRing.residue O).comp ψ =
        (aeval (fun i => IsLocalRing.residue O ⟨z i, hz i⟩)).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          aeval_C]
        rw [eq_ratCast (algebraMap ℚ _) r]
        simp [ψ]
        exact eq_ratCast ((IsLocalRing.residue O).comp (rat_algebra_map_to_subring O hO)) r
      · intro i; simp [ψ]
    exact RingHom.congr_fun e P
  rw [algebraicIndependent_iff]
  intro P hP
  by_contra kernel_nonzero
  have hu : IsUnit (ψ P) := (O.valuation_eq_one_iff _).2 (by rw [h1]; exact hind P kernel_nonzero)
  exact (IsLocalRing.residue_ne_zero_iff_isUnit _).2 hu (by rw [h2]; exact hP)

end

end smooth_cutoff_inverse

namespace smooth_cutoff_inverse

theorem evaluation_divisibility_monotone {g g' : ℕ} (hg : g ≤ g') {τ K : Type} [CommRing K] {y : τ → K} {x : K}
    (h : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, hb, he⟩ := h
  exact ⟨H, hH, ⟨hb.1.trans hg, hb.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, he⟩

theorem ring_hom_commutes_with_aeval_adic_valuation_main_theorems {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {σ : Type} (w : σ → R)
    (P : MvPolynomial σ ℤ) : f (aeval w P) = aeval (fun i => f (w i)) P := by
  have e : f.comp (aeval (R := ℤ) w).toRingHom = (aeval (R := ℤ) (fun i => f (w i))).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro i; simp
  exact RingHom.congr_fun e P

theorem coeff_bounded_under {σ : Type} {g : ℕ} (H : MvPolynomial (Option σ) ℤ) (hH : bounded_height_number_field_structure g H)
    (k : ℕ) :
    bounded_height_number_field_structure g ((optionEquivLeft ℤ σ H).coeff k) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_alg_independent_2, -⟩ := bounded_poly_closure_properties_holds σ σ g g 0 0
  exact (h_alg_independent_2 H hH).2 k

end smooth_cutoff_inverse

theorem smooth_cutoff_inverse : base_implies_target_d := by
  classical
  intro G G' hL intro_hypothesis_2 s d N X φ O hy hφ h_j_bound_5 hl
  obtain ⟨h_extra_48, -, h_intro_ctx, -, h_extra_param_2, theta_span_submodule, -⟩ := intro_hypothesis_2
  have h_bounded_4 := hL.1
  have hG : ∀ b, b ≤ G b := fun b => (h_bounded_4.lower_tail_sup b).le
  let E : alg_indep_data_algebraic_independence_bounding := { K := X.K, τ := Fin X.n, y := X.τ, indep := X.basis.1 }
  have hn : X.n ≤ s := by
    have hT : Function.Injective X.T := fun a b h =>
      X.basis.1.injective (by show X.y (X.T a) = X.y (X.T b); rw [h])
    have := Fintype.card_le_of_injective _ hT
    simp only [Fintype.card_fin] at this
    exact this.trans hy.1
  obtain ⟨z, ⟨rationals_in_subring, h_xj_in_o⟩, hzs, hind⟩ := h_j_bound_5
  obtain ⟨l, hl⟩ := hl
  obtain ⟨l₀, -, hl₀⟩ :=
    Finset.univ.exists_max_image (fun i => O.valuation (φ i)) ⟨l, Finset.mem_univ _⟩
  have hφ₀ : φ l₀ ∉ O := by
    intro h
    apply hl
    rw [← O.valuation_le_one_iff] at h ⊢
    exact (hl₀ l (Finset.mem_univ _)).trans h
  have h_phi_ne_zero_2 : φ l₀ ≠ 0 := fun h => hφ₀ (h ▸ O.zero_mem)
  set π := (φ l₀)⁻¹ with pi_def_eq
  have h_val_lt_one_11 : O.valuation π < 1 := by
    rw [← O.mem_nonunits_iff, O.mem_nonunits_iff_or]
    right; rwa [inv_inv]
  have pi_in_ring : π ∈ O := O.mem_of_valuation_le_one _ h_val_lt_one_11.le
  have pi_ne_zero_2 : π ≠ 0 := inv_ne_zero h_phi_ne_zero_2
  set x : Fin N → X.K := fun i => φ i * π with h_x_def
  have hx : ∀ i, x i ∈ O := by
    intro i
    rw [← O.valuation_le_one_iff]
    simp only [h_x_def, pi_def_eq, map_mul, map_inv₀]
    exact mul_inv_le_one_of_le₀ (hl₀ i (Finset.mem_univ _)) zero_le
  letI : CharZero (IsLocalRing.ResidueField O) := smooth_cutoff_inverse.residue_field_char_zero_rational_approximation_integer_relations O rationals_in_subring
  let E' : alg_indep_data_algebraic_independence_bounding :=
    { K := IsLocalRing.ResidueField O
      τ := Fin (X.n - 1)
      y := fun j => IsLocalRing.residue O ⟨z j, h_xj_in_o j⟩
      indep := smooth_cutoff_inverse.independent_elements_valuation_one O rationals_in_subring z h_xj_in_o hind }
  let r : Fin N → E'.K := fun i => IsLocalRing.residue O ⟨x i, hx i⟩
  have h_norm_le_add : bounded_dependence_with_constant (G s) E.y π := (h_extra_48 E s (φ l₀) (φ l₀) (hφ.2 l₀) (hφ.2 l₀)).2.2.2.1
  have hxs : ∀ i, bounded_dependence_with_constant (G (G s)) E.y (x i) := fun i =>
    (h_extra_48 E (G s) (φ i) π (smooth_cutoff_inverse.evaluation_divisibility_monotone (hG s) (hφ.2 i)) h_norm_le_add).2.1
  have hr : ∀ i, bounded_dependence_with_constant (G (G (G s))) E'.y (r i) := by
    intro i
    let w : Option (Option (Fin (X.n - 1))) → X.K := fun o => o.elim π fun o' => o'.elim (x i) z
    have pfaffian_as_determinant_of_submatrix : s ≤ G (G s) := (hG s).trans (hG _)
    have h_nested_poly_bounded : E.good_tuple_structure_truncated_gauge_approximation (G (G s)) w := by
      refine ⟨?_, ?_, ?_⟩
      · show Fintype.card (Fin X.n) ≤ _; simp only [Fintype.card_fin]; exact hn.trans pfaffian_as_determinant_of_submatrix
      · simp only [Fintype.card_option, Fintype.card_fin]
        have := h_bounded_4.grows_at_least_b_plus_two s
        have := hG (G s)
        omega
      · rintro (_ | _ | j)
        · exact smooth_cutoff_inverse.evaluation_divisibility_monotone (hG _) h_norm_le_add
        · exact hxs i
        · exact smooth_cutoff_inverse.evaluation_divisibility_monotone pfaffian_as_determinant_of_submatrix (hzs j)
    have hnot : ¬ AlgebraicIndependent ℚ w := by
      intro hw
      have h1 := hw.cardinalMk_le_trdeg
      rw [← X.basis.cardinalMk_eq_trdeg] at h1
      simp only [Cardinal.mk_fintype, Fintype.card_option, Fintype.card_fin, Nat.cast_le] at h1
      omega
    obtain ⟨H, h_alg_indep_apply, h_second_component_24, split_factor⟩ := h_intro_ctx E (G (G s)) _ w h_nested_poly_bounded hnot
    let π' : O := ⟨π, pi_in_ring⟩
    let w' : Option (Fin (X.n - 1)) → O := fun o => o.elim ⟨x i, hx i⟩ fun j => ⟨z j, h_xj_in_o j⟩
    have h_comap_bound : aeval (fun o => o.elim π' w') H = 0 := by
      have e : O.subtype (aeval (fun o => o.elim π' w') H) = 0 := by
        rw [smooth_cutoff_inverse.ring_hom_commutes_with_aeval_adic_valuation_main_theorems]
        have embed_torsion : (fun o : Option (Option (Fin (X.n - 1))) => O.subtype (o.elim π' w')) = w := by
          funext o; rcases o with _ | _ | j <;> rfl
        rw [embed_torsion]; exact split_factor
      exact (map_eq_zero_iff O.subtype Subtype.val_injective).1 e
    have h_pi_in_subring : π' ∈ IsLocalRing.maximalIdeal O := (O.valuation_lt_one_iff π').2 h_val_lt_one_11
    have pi_ne_zero_4 : π' ≠ 0 := fun h => pi_ne_zero_2 (congrArg Subtype.val h)
    obtain ⟨hP0, hP⟩ := smooth_cutoff_inverse.trailing_coeff_nonzero_mod_maximal O π' pi_ne_zero_4 h_pi_in_subring w' H h_alg_indep_apply h_comap_bound
    refine ⟨_, hP0, smooth_cutoff_inverse.coeff_bounded_under H h_second_component_24 _, ?_⟩
    have embed_torsion : (fun j => IsLocalRing.residue O (w' j)) = fun o => o.elim (r i) E'.y := by
      funext o; rcases o with _ | j <;> rfl
    rw [← embed_torsion]; exact hP
  have hr1 : r l₀ = 1 := by
    show IsLocalRing.residue O ⟨x l₀, hx l₀⟩ = 1
    rw [show (⟨x l₀, hx l₀⟩ : O) = 1 from Subtype.ext (by simp [h_x_def, pi_def_eq, h_phi_ne_zero_2])]
    exact map_one _
  have hg1 : s ≤ G (G (G s)) := (hG s).trans ((hG _).trans (hG _))
  obtain ⟨a, ha0, habs, hrel⟩ := smooth_cutoff_inverse.integer_relation_lift hG theta_span_submodule h_extra_param_2 E' (G (G (G s))) N r l₀
    hr1 (by show Fintype.card (Fin (X.n - 1)) ≤ _; simp only [Fintype.card_fin]; omega)
    (hφ.1.trans hg1) hr
  refine ⟨a, ha0, fun i => (habs i).trans (Nat.pow_le_pow_right (by norm_num) ?_), ?_⟩
  · have h5 : G (G (G (G (G s)))) = G^[5] s := rfl
    have prime_ideal_div_tools : N ≤ G^[5] s := hφ.1.trans (h_bounded_4.le_iterate_self 5 s)
    rw [h5]
    exact hL.le (h_bounded_4.entropy_subadditive le_rfl prime_ideal_div_tools) (by norm_num)
  · intro c hc
    apply hrel c
    have e : (∑ i, smooth_cutoff_inverse.rat_algebra_map_to_subring O rationals_in_subring (c i) * (⟨x i, hx i⟩ : O)) =
        (⟨π, pi_in_ring⟩ : O) * ⟨_, hc⟩ := by
      apply Subtype.ext
      simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, Finset.mul_sum,
        Algebra.smul_def]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [smooth_cutoff_inverse.rat_algebra_map_to_subring, h_x_def, eq_ratCast]
      ring
    have e2 := congrArg (IsLocalRing.residue O) e
    rw [map_mul, (IsLocalRing.residue_eq_zero_iff (⟨π, pi_in_ring⟩ : O)).2
      ((O.valuation_lt_one_iff ⟨π, pi_in_ring⟩).2 h_val_lt_one_11),
      zero_mul, map_sum] at e2
    rw [← e2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul]
    congr 1
    exact (eq_ratCast ((IsLocalRing.residue O).comp (smooth_cutoff_inverse.rat_algebra_map_to_subring O rationals_in_subring)) (c i)).symm

end bounded_height_framework.height_bound_conjectures_2.reduction_axioms
