import Proofs.galois_stable_integral_closure
import Proofs.valuation_ring_domination
import Proofs.mv_poly_eval_subring

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.H.geometric_nullstellensatz_condition
open Polynomial matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds almost_complex_lattice_automorphic.N
variable {K L R : Type} [Field K] [Field L] [CommRing R] {j : R →+* L} {π : R} {O : ValuationSubring L}

theorem Z_satisfies_relation {a b : L} (h : O.valuation (a - b) < 1) (hb : b ∈ O) : a ∈ O :=
  sub_add_cancel a b ▸ add_mem (O.mem_of_valuation_le_one _ h.le) hb
theorem valuation_le_instance {a : L} (h : a ∈ O) : O.valuation a ≤ 1 := (O.valuation_le_one_iff _).2 h
theorem valuation_eq_one_for_units {a : L} (h : a ∈ O) (h' : a⁻¹ ∈ O) (a0 : a ≠ 0) : O.valuation a = 1 :=
  (valuation_le_instance h).eq_or_lt.resolve_right fun l => (O.mem_nonunits_iff_or.1 (O.mem_nonunits_iff.2 l)).elim a0 (· h')
theorem automorphism_preserves_subring {g : L ≃+* L} (a : ∀ b ∈ O, O.valuation (g b - b) < 1) (c : L) (hb : g c ∈ O) : c ∈ O := by_contra fun n => by
  have l : O.valuation c⁻¹ < 1 := O.mem_nonunits_iff.1 (O.mem_nonunits_iff_or.2 (.inr (by rwa [inv_inv])))
  have := O.valuation.map_add_lt (a _ (O.mem_of_valuation_le_one _ l.le)) l
  rw [sub_add_cancel, map_inv₀ g, ← O.mem_nonunits_iff, O.mem_nonunits_iff_or, inv_inv, inv_eq_zero, g.map_eq_zero_iff] at this
  exact this.elim (fun e => n (e ▸ zero_mem O)) (· hb)

def lifting_data_pade_approximation_main (O : ValuationSubring L) : Subgroup (L ≃+* L) where
  carrier := {g | ∀ b ∈ O, O.valuation (g b - b) < 1}
  one_mem' b _ := show O.valuation (b - b) < 1 by rw [sub_self, map_zero]; exact zero_lt_one
  mul_mem' {g h} a c b hb := by
    have := O.valuation.map_add_lt (a (h b) (Z_satisfies_relation (c b hb) hb)) (c b hb)
    rwa [sub_add_sub_cancel] at this
  inv_mem' {g} a b hb := by
    obtain ⟨c, rfl⟩ := g.surjective b
    rw [O.valuation.map_sub_swap, show g⁻¹ (g c) = c from g.symm_apply_apply c]
    exact a c (automorphism_preserves_subring a c hb)

theorem matrix_power_fixpoint {g : L ≃+* L} {u : L} (h : g u = u) (i : ℕ) : (g ^ i) u = u := by
  induction i with
  | zero => rw [pow_zero]; rfl
  | succ i ih => rw [pow_succ]; exact (congrArg (g ^ i) h).trans ih
theorem affine_transform {g : L ≃+* L} {b : L} (s : Finset L) (h : ∀ i, (g ^ i) b ∈ s) {d : ℕ} (hd : s.card ≤ d) :
    (g ^ d.factorial) b = b := by
  have key : ∀ a c, a < c → c ∈ Finset.range (d + 1) → (g ^ a) b = (g ^ c) b → (g ^ d.factorial) b = b := fun a c l hc e => by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt l
    obtain ⟨q, hq⟩ := Nat.dvd_factorial r.succ_pos (show r + 1 ≤ d by have := Finset.mem_range.1 hc; omega)
    rw [add_assoc, pow_add] at e
    rw [hq, pow_mul]
    exact matrix_power_fixpoint ((g ^ a).injective e).symm q
  obtain ⟨a, ha, c, hc, ne, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.range (d + 1)) (t := s)
    (by rw [Finset.card_range]; omega) (f := fun i => (g ^ i) b) fun i _ => h i
  exact ne.lt_or_gt.elim (key a c · hc e) (key c a · ha e.symm)

theorem semitriviality_mod_p (hn : ∀ n : ℕ, n ≠ 0 → O.valuation n = 1) {g : L ≃+* L} (hg : g ∈ lifting_data_pade_approximation_main O) {b u : L} (hu : g u = u) {r : ℕ}
    (height_zero_real : r ≠ 0) (hr : (g ^ r) b = b) (e : O.valuation (g b - b) = O.valuation u) : g b = b := by
  by_contra ne
  have u0 : O.valuation u ≠ 0 := e ▸ O.valuation.ne_zero_iff.2 (sub_ne_zero.2 ne)
  have c1 : O.valuation ((g b - b) / u) = 1 := by rw [map_div₀, e, div_self u0]
  have := O.valuation.map_sum_lt (s := Finset.range r) one_ne_zero fun i _ =>
    pow_mem hg i _ (O.mem_of_valuation_le_one _ c1.le)
  rw [Finset.sum_sub_distrib, Finset.sum_congr rfl fun i _ => show (g ^ i) ((g b - b) / u) = ((g ^ (i + 1)) b - (g ^ i) b) / u by
      rw [map_div₀, map_sub, matrix_power_fixpoint hu, pow_succ]; rfl, ← Finset.sum_div, Finset.sum_range_sub fun i => (g ^ i) b, hr,
    show (g ^ 0) b = b by rw [pow_zero]; rfl, sub_self, zero_div, zero_sub, O.valuation.map_neg, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, map_mul, hn r height_zero_real, c1, mul_one] at this
  exact this.false

theorem subfield_closure_ratio {b : L} (h : b ∈ Subfield.closure (Set.range j)) : ∃ x y, j x / j y = b := by
  rw [Subfield.mem_closure_iff, ← RingHom.coe_range, Subring.closure_eq] at h
  obtain ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, e⟩ := h
  exact ⟨x, y, e⟩
theorem injective_j_generates_subfield (hj : Function.Injective j) : fraction_ring_embedding (Subfield.closure (Set.range j)) j := by
  refine ⟨hj, fun x => ⟨⟨_, Subfield.subset_closure ⟨x, rfl⟩⟩, rfl⟩, fun b => ?_⟩
  obtain ⟨x, y, e⟩ := subfield_closure_ratio b.2
  by_cases hy : y = 0
  · refine ⟨0, 1, fun e => one_ne_zero (α := L) (by rw [← map_one j, e, map_zero]), ?_⟩
    change (b : L) * _ = _
    simp [← e, hy]
  · refine ⟨x, y, hy, ?_⟩
    change (b : L) * _ = _
    rw [← e, div_mul_cancel₀ _ fun e' => hy (hj (e'.trans (map_zero j).symm))]

theorem aeval_eq_implies_integral [Algebra K L] [IsDomain R] [Algebra.IsAlgebraic K L] [UniqueFactorizationMonoid R] (hF : fraction_ring_embedding K j) (hπ : Prime π)
    (h : Over j π O) {g : L ≃+* L} (i : monotone_predicate_le j O g) : g ∈ lifting_data_pade_approximation_main O := fun _ hb =>
  monotone_predicate_le.lo (fun x => (h x).1) (g := (g : L →+* L)) i (let ⟨_, q⟩ := unit_avoidance_subset hF hπ h hb; ⟨_, q⟩)

variable [CharZero L] {σ : Type} {T : σ → L}

theorem transcendence_basis_in_subfield {S : Subfield L} (h : ∀ i, T i ∈ S) {a : L} (ha : a ∈ kernel_sub T) : a ∈ S :=
  (IntermediateField.adjoin_le_iff (T := S.toIntermediateField fun q => SubfieldClass.ratCast_mem _ q)).2
    (Set.range_subset_iff.2 h) ha
theorem algebraic_over_transcendence_subfield (hT : IsTranscendenceBasis ℚ T) {S : Subfield L} (h : ∀ i, T i ∈ S) : Algebra.IsAlgebraic S L :=
  have := hT.isAlgebraic_field
  ⟨fun a => IsIntegral.isAlgebraic ((den_one_iff_int_mul (algebraMap S L)).2 fun O hO =>
    (den_one_iff_int_mul (algebraMap (kernel_sub T) L)).1 (Algebra.IsIntegral.isIntegral (R := kernel_sub T) a) O fun x => hO ⟨_, transcendence_basis_in_subfield h x.2⟩)⟩
def automorphism_as_algebra_equiv (g : L ≃+* L) (h : ∀ i, g (T i) = T i) : L ≃ₐ[kernel_sub T] L :=
  .ofRingEquiv (f := g) fun x => transcendence_basis_in_subfield (S := (g : L →+* L).eqLocusField (.id L)) h x.2

variable [IsAlgClosed L]

theorem twisted_gl_map (f : K →+* L) (hK : ∀ x, f x ∈ O) {τ : L} (t0 : τ ≠ 0) (l : O.valuation τ < 1)
    (al : Algebra.IsAlgebraic (Subfield.closure (Set.range (eval₂RingHom f τ))) L) {ω : K} (w_is_grade_zero : ω ≠ 0) :
    ∃ κ ∈ lifting_data_pade_approximation_main O, κ τ = f ω * τ ∧ ∀ x, κ (f x) = f x := by
  have res : ∀ s, O.valuation s < 1 → ∀ P : K[X], O.valuation (P.eval₂ f s - f (P.coeff 0)) < 1 := fun s l P => by
    rw [← divX_eval2_identity, map_mul]
    exact value_group_mul_lt_one (valuation_le_instance (eval_pair_in hK (O.mem_of_valuation_le_one _ l.le) _)) l
  have h : Over (eval₂RingHom f τ) X O := fun P => ⟨Z_satisfies_relation (res τ l P) (hK _), ⟨fun h => X_dvd_iff.2 <| by_contra fun n =>
    h.ne (valuation_eq_one_if_close (res τ l P) (valuation_eq_one_for_units (hK _) (map_inv₀ f _ ▸ hK _) ((_root_.map_ne_zero f).2 n))), fun e => by
      have := res τ l P
      rwa [X_dvd_iff.1 e, map_zero, sub_zero] at this⟩⟩
  have inj : Function.Injective (eval₂RingHom f τ) := (injective_iff_map_eq_zero _).2 fun P e => by_contra fun p0 => by
    obtain ⟨n, Q, nd, rfl⟩ := WfDvdMonoid.max_power_factor p0 irreducible_X
    rw [map_mul, map_pow, coe_eval₂RingHom, eval₂_X] at e
    exact nd ((h Q).2.1 (by
      rw [coe_eval₂RingHom, (mul_eq_zero.1 e).resolve_left (pow_ne_zero _ t0), map_zero]; exact zero_lt_one))
  have hF := injective_j_generates_subfield inj
  obtain ⟨κ, hκ⟩ : ∃ κ : L ≃+* L, ∀ P, κ (eval₂RingHom f τ P) = P.eval₂ f (f ω * τ) := by
    letI := (eval₂RingHom f τ).toAlgebra
    haveI : Module.IsTorsionFree K[X] L := Module.isTorsionFree_iff_algebraMap_injective.2 inj
    haveI : IsAlgClosure K[X] L := ⟨inferInstance, ⟨exists_nonzero_poly_vanishing_analytic_structural_axioms hF⟩⟩
    letI := invertibleOfNonzero w_is_grade_zero
    refine ⟨IsAlgClosure.equivOfEquiv L L (algEquivCMulXAddC ω 0).toRingEquiv, fun P =>
      (IsAlgClosure.equivOfEquiv_algebraMap L L _ P).trans ?_⟩
    change eval₂ f τ (aeval (C ω * X + C 0) P) = _
    rw [← comp_eq_aeval, eval₂_comp]
    simp
  have l' : O.valuation (f ω * τ) < 1 := map_mul O.valuation _ _ ▸ value_group_mul_lt_one (valuation_le_instance (hK _)) l
  obtain ⟨g, hg⟩ := exists_galois_approximating_kappa (K := Subfield.closure (Set.range (eval₂RingHom f τ))) (fun x => (hF.mem x).imp fun _ => .symm)
    (fun x => (h x).1) (κ : L →+* L) (fun P => (hκ P).symm ▸ Z_satisfies_relation (res _ l' P) (hK _)) (by
      rintro _ ⟨b, rfl⟩ i
      obtain ⟨P, e⟩ := hF.integral_element_in_image_transcendence_valuation_bounds i
      rw [← e, RingHom.coe_coe, hκ, ← sub_sub_sub_cancel_right _ _ (f (P.coeff 0))]
      exact O.valuation.map_sub_lt (res _ l' P) (res τ l P))
  have e : ∀ P : K[X], (g.toRingEquiv.trans κ) (P.eval₂ f τ) = P.eval₂ f (f ω * τ) := fun P =>
    (congrArg κ (hF.gamma_in_level3_implies_L_property g P)).trans (hκ P)
  exact ⟨g.toRingEquiv.trans κ, aeval_eq_implies_integral hF prime_X h hg, by simpa only [eval₂_X] using e X,
    fun x => by simpa only [eval₂_C] using e (C x)⟩

omit [IsAlgClosed L] [CharZero L] in
theorem subfield_elem_in_ordering [DecidableEq σ] {i₀ : σ} (h : Over (eval_ring_hom_transcendence_valuation_bounds_3 T) (MvPolynomial.X i₀) O) {b : L}
    (hb : b ∈ Subfield.closure (Set.range (eval_ring_hom_transcendence_valuation_bounds_3 (Function.update T i₀ 0)))) : b ∈ O := by
  have z : ∀ (T : σ → L) (y : MvPolynomial σ ℤ), eval_ring_hom_transcendence_valuation_bounds_3 T (MvPolynomial.aeval (Function.update MvPolynomial.X i₀ 0) y) =
      eval_ring_hom_transcendence_valuation_bounds_3 (Function.update T i₀ 0) y := fun T y => by
    rw [adjoin_aeval_eq, adjoin_aeval_eq, MvPolynomial.comp_aeval_apply]
    congr 2
    funext i
    by_cases e : i = i₀ <;> simp [e]
  obtain ⟨x, y, rfl⟩ := subfield_closure_ratio hb
  by_cases y0_in_domain_X : eval_ring_hom_transcendence_valuation_bounds_3 (Function.update T i₀ 0) y = 0
  · rw [y0_in_domain_X, div_zero]; exact zero_mem _
  refine ratfunc_membership (w := eval_ring_hom_transcendence_valuation_bounds_3 (Function.update T i₀ 0) y) (z T y ▸ h.lift_mul_invariance fun ⟨w, e⟩ => y0_in_domain_X ?_) ?_
  · have := z (Function.update T i₀ 0) y
    rw [e, Function.update_idem] at this
    rw [← this]
    simp
  · rw [mul_div_cancel₀ _ y0_in_domain_X, ← z]
    exact (h _).1

theorem automorphism_power_factorization_height_bound_galois_descent : automorphism_power_factorization_analytic_structural_axioms := by
  intro σ L _ _ _ _ _ T hT i₀ E O s ι mu_prime_at_base h hι h_schwarz_monotonicity
  classical
  have := hT.isAlgebraic_field
  have hF := algebraic_independence_implies_property hT.1
  have d := valuation_ring_element_in_valuation hT.1 h
  have := extension_is_galois (K := kernel_sub T) (L := L)
  have t0 : T i₀ ≠ 0 := hT.1.ne_zero i₀
  have l : O.valuation (T i₀) < 1 := d.lt
  have fin : (⋃ b ∈ (s : Set L), Set.range fun g : L ≃ₐ[kernel_sub T] L => g b - b).Finite :=
    s.finite_toSet.biUnion fun b _ => ((ev_const b).comp (· - b)).range_finite
  choose! e k he using fun c (c0 : c ≠ 0) => d.prime_exponent_existence (Algebra.IsIntegral.isIntegral c) c0
  obtain ⟨m, m0, hm⟩ : ∃ m, 0 < m ∧ ∀ c ∈ fin.toFinset, c ≠ 0 → e c ∣ m := ⟨(fin.toFinset.sup e).factorial,
    Nat.factorial_pos _, fun c hc c0 => Nat.dvd_factorial (he c c0).1 (Finset.le_sup hc)⟩
  obtain ⟨τ, hτ⟩ := IsAlgClosed.exists_pow_nat_eq (T i₀) m0
  obtain ⟨ω, hω⟩ := IsAlgClosed.exists_pow_nat_eq (ι τ / τ) mu_prime_at_base
  have h_intro_56 : τ ≠ 0 := fun e => t0 (by rw [← hτ, e, zero_pow m0.ne'])
  have w_of_EE_identity : ω ^ (E * m) = 1 := by rw [pow_mul, hω, div_pow, ← map_pow, hτ, hι, div_self t0]
  let kappa_injective := Subfield.closure (Set.range (eval_ring_hom_transcendence_valuation_bounds_3 (Function.update T i₀ 0)))
  have hk : ∀ i, i ≠ i₀ → T i ∈ algebraicClosure kappa_injective L := fun i n =>
    algebraMap_mem (algebraicClosure kappa_injective L) ⟨T i, Subfield.subset_closure ⟨MvPolynomial.X i, by simp [n]⟩⟩
  obtain ⟨κ, hypothesis_8, matrix_right_inverse, matrix_left_inverse⟩ := twisted_gl_map (O := O) (algebraMap (algebraicClosure kappa_injective L) L) (fun x =>
    (den_one_iff_int_mul (algebraMap kappa_injective L)).1 (mem_algebraicClosure_iff'.1 x.2) O fun y => subfield_elem_in_ordering h y.2) h_intro_56
    (not_le.1 fun n => l.not_ge (by rw [← hτ, map_pow]; exact one_le_pow_of_one_le' n m))
    (algebraic_over_transcendence_subfield hT fun i => Subfield.subset_closure (by
      obtain rfl | n := eq_or_ne i i₀
      exacts [⟨X ^ m, by simp [hτ]⟩, ⟨C ⟨_, hk i n⟩, eval₂_C _ _⟩]))
    (ω := ⟨ω, mem_algebraicClosure_iff'.2 (IsIntegral.of_pow (mul_pos mu_prime_at_base m0) (w_of_EE_identity ▸ isIntegral_one))⟩)
    fun e => zero_ne_one (α := L) (by rw [← w_of_EE_identity, show ω = 0 from congrArg Subtype.val e, zero_pow (mul_pos mu_prime_at_base m0).ne'])
  replace matrix_right_inverse : κ τ = ω * τ := matrix_right_inverse
  have unit_shift_lemma : ∀ i, i ≠ i₀ → κ (T i) = T i := fun i n => matrix_left_inverse ⟨_, hk i n⟩
  have pair_four_eq_neg_2 : κ ω = ω := matrix_left_inverse ⟨ω, mem_algebraicClosure_iff'.2 (IsIntegral.of_pow (mul_pos mu_prime_at_base m0) (w_of_EE_identity ▸ isIntegral_one))⟩
  have K_difference_in_span : ∀ i, (κ ^ i) τ = ω ^ i * τ := fun i => by
    induction i with
    | zero => rw [pow_zero, pow_zero, one_mul]; rfl
    | succ i ih =>
      rw [pow_succ', show (κ * κ ^ i) τ = κ ((κ ^ i) τ) from rfl, ih, map_mul, map_pow, pair_four_eq_neg_2, matrix_right_inverse]
      ring
  refine ⟨κ, by rw [← hτ, ← pow_mul, map_pow, matrix_right_inverse, mul_pow, mul_comm m, w_of_EE_identity, one_mul], unit_shift_lemma, fun b hb => hypothesis_8 b (h.over_element_in_subring hb),
    fun b hb => ?_⟩
  obtain ⟨g, hg⟩ : ∃ g, g = (κ ^ E)⁻¹ * ι := ⟨_, rfl⟩
  have q : ∀ b, g b = b ↔ ι b = (κ ^ E) b := fun b => hg ▸ (κ ^ E).symm_apply_eq
  have special_powers_result : g τ = τ := (q _).2 (by rw [K_difference_in_span, hω, div_mul_cancel₀ _ h_intro_56])
  have seq_q_param_toM : ∀ i, g (T i) = T i := fun i => by
    obtain rfl | n := eq_or_ne i i₀
    exacts [by rw [← hτ, map_pow, special_powers_result], (q _).2 (by rw [hι, matrix_power_fixpoint (unit_shift_lemma i n)])]
  refine (q b).1 (by_contra fun ne => ne ?_)
  have c0 := sub_ne_zero.2 ne
  obtain ⟨r, hr⟩ := hm (g b - b) (fin.mem_toFinset.2 (Set.mem_biUnion hb ⟨automorphism_as_algebra_equiv g seq_q_param_toM, rfl⟩)) c0
  have f := (ev_const (K := kernel_sub T) b).range_finite
  refine semitriviality_mod_p d.nat (hg ▸ mul_mem (inv_mem (pow_mem hypothesis_8 E)) (aeval_eq_implies_integral hF MvPolynomial.X_prime h fun a i => h_schwarz_monotonicity a (mem_adjoin_iff_isIntegral_transcendence_valuation_bounds.2 i)))
    (u := τ ^ (r * k (g b - b))) (by rw [map_zpow₀, special_powers_result]) (Nat.factorial_ne_zero _) (affine_transform f.toFinset (fun i =>
      f.mem_toFinset.2 ⟨automorphism_as_algebra_equiv (g ^ i) fun n => matrix_power_fixpoint (seq_q_param_toM n) i, rfl⟩) le_rfl)
    ((pow_left_inj₀ zero_le zero_le (Nat.one_le_iff_ne_zero.1 (he _ c0).1)).1 ((he _ c0).2.2.trans ?_))
  change O.valuation (T i₀) ^ _ = _
  rw [← hτ, map_pow, map_zpow₀, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, hr]
  congr 1
  push_cast
  ring

end almost_complex_lattice_automorphic.H.geometric_nullstellensatz_condition
