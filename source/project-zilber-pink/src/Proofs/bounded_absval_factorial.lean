import Proofs.integral_element_analytic
import Proofs.schwarz_lemma_heights
import Proofs.cyclotomic_height_bounds_2
import Proofs.germ_ring_evaluation

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.Z.geometric_nullstellensatz_condition
open Matrix MvPolynomial Function Filter Topology
open matrix_quadratic_form_bounds.F (algebraic_closure_Q_in_C coefficient_vanishing_ideal)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (number_field_growth_data minimal_height_height_bounds_and_theta_series_approximation aeval_eigenvalue_map)

lemma pair_action_identity {κ G : Type} [Field G] (η : κ → ℂ) (y : κ → G) (h : ∀ P : MvPolynomial κ ℤ, aeval η P = 0 ↔ aeval y P = 0) :
    ∃ (K : Type) (_ : Field K) (e : κ → K) (j : K →+* ℂ) (ι : K →+* G), (∀ c, j (e c) = η c) ∧ (∀ c, ι (e c) = y c) ∧
      ∀ T : Subfield K, (∀ c, e c ∈ T) → ∀ a, a ∈ T := by
  let f : MvPolynomial κ ℤ →+* ℂ := (aeval η).toRingHom
  have := RingHom.ker_isPrime f
  have i_two_ge_one := RingHom.kerLift_injective f
  have inv_gamma_mul_eq_one := RingHom.lift_injective_of_ker_le_ideal (RingHom.ker f) (f := (aeval y).toRingHom) (fun P => (h P).1) fun P => (h P).2
  refine ⟨FractionRing (MvPolynomial κ ℤ ⧸ RingHom.ker f), inferInstance, fun c => algebraMap _ _ (Ideal.Quotient.mk (RingHom.ker f) (X c)),
    IsFractionRing.lift i_two_ge_one, IsFractionRing.lift inv_gamma_mul_eq_one, fun c => (IsFractionRing.lift_algebraMap i_two_ge_one _).trans (aeval_X η c),
    fun c => (IsFractionRing.lift_algebraMap inv_gamma_mul_eq_one _).trans (aeval_X y c), fun T hT a => ?_⟩
  have m : ∀ b, algebraMap (MvPolynomial κ ℤ ⧸ RingHom.ker f) _ b ∈ T := fun b => by
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective b
    induction P using MvPolynomial.induction_on with
    | C a => rw [eq_intCast, map_intCast, map_intCast]; exact intCast_mem T a
    | add p q a b => rw [map_add, map_add]; exact add_mem a b
    | mul_X p i a => rw [map_mul, map_mul]; exact mul_mem a (hT i)
  obtain ⟨b, c, -, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial κ ℤ ⧸ RingHom.ker f) a
  exact T.div_mem (m b) (m c)
def transcendental_witness {k : Type} [Field k] (v : AbsoluteValue k ℝ) (s : ℝ) : Prop := 0 ≤ s ∧ ∀ p q, v (p + q) ≤ Real.exp s * max (v p) (v q)
lemma factorial_bound_for_polynomial_evaluation {σ : Type} (P : MvPolynomial σ ℚ) : ∀ᶠ N : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (k : Type) [Field k] [CharZero k]
    (v : AbsoluteValue k ℝ) s (y : σ → k), transcendental_witness v s → (∀ i, v (y i) ≤ 1) → v (N.factorial * aeval y P) ≤ Real.exp s ^ n := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    filter_upwards [eventually_ge_atTop a.den] with N hN
    obtain ⟨b, hb⟩ := Nat.dvd_factorial a.den_pos hN
    filter_upwards [eventually_ge_atTop (b * a.num.natAbs)] with n hn k _ _ v s y p _
    have := theta_series_lie_algebra.height_bounds_and_theta_series_approximation.ultrametric_sum_bound_height_bounds_and_theta_series_approximation v p.1 p.2 (Finset.range (b * a.num.natAbs)) (fun _ => 1) zero_le_one fun _ => v.map_one.le
    rw [Finset.sum_const, Finset.card_range, nsmul_one, mul_one, Nat.cast_mul, map_mul] at this
    have e : v (a.num.natAbs : k) = v a.num := by
      rcases a.num.natAbs_eq with c | c
      · rw [← Int.cast_natCast, ← c]
      · rw [← Int.cast_natCast, ← v.map_neg, ← Int.cast_neg, ← c]
    rw [aeval_C, eq_ratCast, hb, Nat.cast_mul, mul_right_comm, Rat.cast_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 a.den_ne_zero),
      map_mul, mul_comm, ← e]
    exact this.trans (pow_le_pow_right₀ (Real.one_le_exp p.1) hn)
  | add P Q a b =>
    filter_upwards [a, b] with N a b
    filter_upwards [(tendsto_sub_atTop_nat 1).eventually (a.and b), eventually_ge_atTop 1] with n c hn k _ _ v s y p h
    rw [map_add, mul_add, ← Nat.sub_add_cancel hn, pow_succ']
    exact (p.2 _ _).trans (mul_le_mul_of_nonneg_left (max_le (c.1 k v s y p h) (c.2 k v s y p h)) (Real.exp_nonneg s))
  | mul_X P i a =>
    refine a.mono fun N a => a.mono fun n c k _ _ v s y p h => ?_
    rw [map_mul (aeval y), aeval_X, ← mul_assoc, map_mul]
    exact (mul_le_of_le_one_right (v.nonneg _) (h i)).trans (c k v s y p h)
lemma factorial_bound_for_monic_polynomial_roots {σ : Type} {Q : Polynomial (MvPolynomial σ ℚ)} (m : Q.Monic) : ∀ᶠ N : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
    ∀ (k : Type) [Field k] [CharZero k] (v : AbsoluteValue k ℝ) s (y : σ → k), transcendental_witness v s → (∀ i, v (y i) ≤ 1) →
      ∀ z, Q.eval₂ (aeval y : _ →ₐ[ℚ] k) z = 0 → v (N.factorial * z) ≤ Real.exp s ^ n := by
  filter_upwards [factorial_bound_for_polynomial_evaluation (σ := σ) 1, eventually_all.2 fun i : Fin Q.natDegree => factorial_bound_for_polynomial_evaluation (Q.coeff i)] with N a b
  filter_upwards [a, (tendsto_sub_atTop_nat Q.natDegree).eventually (eventually_all.2 b), eventually_ge_atTop Q.natDegree]
    with n a b hn k _ _ v s y p h z e
  rcases le_or_gt (v z) 1 with c | c
  · have := a k v s y p h
    rw [map_one, mul_one] at this
    rw [map_mul]
    exact (mul_le_of_le_one_right (v.nonneg _) c).trans this
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, m.coeff_natDegree, map_one, one_mul, Finset.sum_range] at e
  have := theta_series_lie_algebra.height_bounds_and_theta_series_approximation.ultrametric_sum_bound_height_bounds_and_theta_series_approximation v p.1 p.2 Finset.univ (fun i : Fin Q.natDegree => N.factorial * z * (aeval y (Q.coeff i) * z ^ (i : ℕ)))
    (B := Real.exp s ^ (n - Q.natDegree) * v z ^ Q.natDegree) (by positivity) fun i => by
      rw [mul_mul_mul_comm, map_mul, ← pow_succ', map_pow]
      exact mul_le_mul (b i k v s y p h) (pow_le_pow_right₀ c.le i.2) (by positivity) (by positivity)
  rw [← Finset.mul_sum, show ∑ i : Fin Q.natDegree, aeval y (Q.coeff i) * z ^ (i : ℕ) = _ from eq_neg_of_add_eq_zero_left e,
    map_mul, v.map_neg, map_pow, Finset.card_univ, Fintype.card_fin, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hn] at this
  exact le_of_mul_le_mul_right this (by positivity)
lemma double_submodule_via_product (S : number_field_growth_data) (k₁ : Subfield S.G) (h : ↑k₁ = S.main_hypotheses_bundle_automorphic_transfer_framework_2) (x : ∀ m, S.k m) (hx : IsAlgebraic k₁ (S.gl_int_to_matrix_R x)) : S.gl_int_to_matrix_R x ∈ S.main_hypotheses_bundle_automorphic_transfer_framework_2 := by
  obtain ⟨p, hp, e⟩ := hx.isIntegral
  choose c C c1 c2 using fun k => h.subset (p.coeff k).2
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, map_one, one_mul] at e
  generalize p.natDegree = n at e
  cases n with
  | zero => simp at e
  | succ n =>
    have e' : S.φ (∑ k ∈ Finset.range (n + 1), c k * x ^ k + x ^ (n + 1)) = S.φ 0 := by
      simp only [map_add, map_sum, map_mul, map_pow, map_zero]
      refine Eq.trans ?_ e
      congr 1
      exact Finset.sum_congr rfl fun k _ => congrArg (· * _) (c1 k).symm
    refine ⟨x, 1 + ∑ k ∈ Finset.range (n + 1), C k, rfl, ?_⟩
    filter_upwards [S.germ_limit_hom_eq_iff_eventually.1 e', (eventually_all_finset (Finset.range (n + 1))).2 fun k _ => c2 k,
      (theta_series_lie_algebra.height_bounds_and_theta_series_approximation.K.small S (n * Real.log 2)).eventually (eventually_le_nhds one_pos)] with m a b d
    have := S.product_sum_eval m
    exact (theta_series_lie_algebra.height_bounds_and_theta_series_approximation.K.weight_entry_bound S (Finset.range (n + 1)) c _ m (theta_series_lie_algebra.height_bounds_and_theta_series_approximation.K.log_height_algebraic_element_bound (by simpa using a))).trans
      (add_le_add d (Finset.sum_le_sum b))
lemma sup_pair_eq_max {k : Type} [Field k] (v : AbsoluteValue k ℝ) (a b : k) : ⨆ i, v (![a, b] i) = max (v a) (v b) :=
  le_antisymm (ciSup_le (Fin.forall_fin_two.2 ⟨le_max_left _ _, le_max_right _ _⟩))
    (max_le (Finite.le_ciSup (fun i => v (![a, b] i)) 0) (Finite.le_ciSup (fun i => v (![a, b] i)) 1))

variable {K : Type} [Field K] [CharZero K] {s : ℕ} {δ : Fin s → Derivation ℚ K K} {L L₀ : Set K} {w : Fin s → K} {n : ℕ}
lemma sub_right_in {G : Type} [Field G] [CharZero G] (ι : K →+* G) (D : Derivation ℚ G G) (d : Derivation ℚ K K) {q : K}
    (h : AlgebraicIndependent ℚ w) (h' : ¬ AlgebraicIndependent ℚ fun o : Option (Fin s) => o.elim q w)
    (e : ∀ a, D (ι (w a)) = ι (d (w a))) : D (ι q) = ι (d q) := by
  obtain ⟨Q, q_bracket_bound, pm_identity⟩ := inst_mem_setOf h h'
  have d1 := theta_series_lie_algebra.K.derivation_chain_rule_mvpolynomial_derivation_transcendence_2 D (fun o : Option _ => ι.toRatAlgHom (o.elim q w)) Q
  have d2 := congrArg ι (theta_series_lie_algebra.K.derivation_chain_rule_mvpolynomial_derivation_transcendence_2 d (fun o : Option _ => o.elim q w) Q)
  simp only [aeval_eigenvalue_map] at d1
  simp only [q_bracket_bound, map_zero, map_add, map_sum, map_mul, Fintype.sum_option, RingHom.toRatAlgHom_apply, Option.elim_some,
    Option.elim_none, e] at d1 d2
  exact mul_left_cancel₀ ((map_ne_zero ι).2 pm_identity) (add_right_cancel (d1.symm.trans d2))
lemma theta_log_map {z c P d E : ℝ} {t e a r : ℕ} (z0 : 0 < z) (c0 : 0 < c) (P0 : 0 < P) (d0 : 0 < d)
    (b : z * (c ^ t * P⁻¹ ^ e * d⁻¹ ^ a) ^ r ≤ Real.exp E) :
    Real.log z + r * (t * Real.log c + e * -Real.log P + a * -Real.log d) ≤ E := by
  replace b := Real.log_le_log (by positivity) b
  rwa [Real.log_exp, Real.log_mul z0.ne' (by positivity), Real.log_pow, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow, Real.log_inv, Real.log_inv] at b
lemma schmidt_subspace_log_bound {k ι : Type} [Field k] [CharZero k] [Fintype ι] (S : good_tuple_structure_polynomial_representation_and_determinant_solvers δ L₀ w) (hL : AuxiliaryDataStructure δ L₀ (n + 1) ⊆ L) {y : L → k} (pt : triplet_structure y)
    (u : ι → L) {c₀ : ι} (u0 : (u c₀).1 = 1) (v : AbsoluteValue k ℝ) {z : k} (z0 : z ≠ 0) {E : ℝ} {t e a r : ℕ}
    (H : ∀ (x x₁ : Fin s → L) c, base_change_data δ L₀ n (Subtype.val '' {q | v (y q) ≤ 1}) (x ·) (x₁ ·) →
      v (z * ev y (u c ^ t * det_delta_matrix δ (x₁ ·) ^ e * (det_delta_matrix δ (x ·))⁻¹ ^ a) ^ r) ≤ Real.exp E) :
    ∃ x : Fin s → L, (∀ b, (x b).1 ∈ AuxiliaryDataStructure δ L₀ n ∧ v (y (x b)) ≤ 1) ∧ ev y (det_delta_matrix δ (x ·)) ≠ 0 ∧
      r * t * Real.log (⨆ c, v (y (u c))) + (Real.log (v z) + ∑ b, -(2 * e * r) * Real.log (max (v (ev y (w b))) 1)) ≤
        a * r * Real.log (v (ev y (det_delta_matrix δ (x ·)))) + E := by
  have V := pt.smul_linear_map v
  have r1 : ∀ q ∈ AuxiliaryDataStructure δ L₀ (n + 1), q ∈ PerfectoidData L := fun q c => mem_integral_closure (hL c)
  have height_zero_real : ∀ q ∈ AuxiliaryDataStructure δ L₀ (0 + 1), q ∈ PerfectoidData L := fun q c => r1 q (mono (by omega) c)
  have im : ∀ q ∈ AuxiliaryDataStructure δ L₀ (n + 1), q ∈ Subtype.val '' {q | v (y q) ≤ 1} ↔ v (ev y q) ≤ 1 := fun q hq =>
    ⟨by rintro ⟨q, h, rfl⟩; rwa [pt.val], fun h => ⟨⟨q, hL hq⟩, (congrArg v (pt.val ⟨q, hL hq⟩)).symm.trans_le h, rfl⟩⟩
  obtain ⟨x, commutator_defect_with_ab⟩ := S.top V r1
  have double_poly_map := S.D_in fun a => (commutator_defect_with_ab.1 a).1
  have ad_J_is_idempotent_cubed := r1 _ (S.inv' _ _ double_poly_map)
  have p := S.to_nat_primrec V commutator_defect_with_ab
  obtain ⟨f1, f2⟩ := S.inversion_preserves_lattice_and_valuation_formula V height_zero_real (fun a => 1 < v (ev y (w a))) S.mem
  have : Nonempty ι := ⟨c₀⟩
  obtain ⟨c, hc⟩ := Finite.exists_max fun c => v (y (u c))
  have c1 : 0 < v (y (u c)) := (one_pos.trans_eq (by rw [← pt.val, u0, V.one])).trans_le (hc c₀)
  have b := H (fun a => ⟨x a, hL (.inl (commutator_defect_with_ab.1 a).1)⟩) (fun a => ⟨_, hL (mono (by omega) (f1 a))⟩) c
    ⟨fun q hq h => (im _ (.inl (S.inv' _ _ hq))).2 (by
        have := S.small V r1 hq
        rwa [if_pos (not_le.1 ((im _ (.inl hq)).not.1 h))] at this),
      fun a => ⟨(commutator_defect_with_ab.1 a).1, f1 a, (im _ (mono (by omega) (f1 a))).2 (S.small V height_zero_real (S.mem a))⟩, fun x' h =>
        (im _ (quotient_in_local_ring (fun a => (h a).1) fun a => (commutator_defect_with_ab.1 a).1)).2 (by
          rw [div_eq_mul_inv, V.mul _ (r1 _ (S.D_in fun a => (h a).1)) _ ad_J_is_idempotent_cubed, V.action_preserves_membership (r1 _ double_poly_map) ad_J_is_idempotent_cubed]
          exact mul_inv_le_one_of_le₀ (commutator_defect_with_ab.le fun a => ⟨(h a).1, (im _ (.inl (h a).1)).1 (h a).2⟩) p.le)⟩
  have m1 := height_zero_real _ (S.D_in f1)
  rw [S.one_2, V.one, Finset.prod_congr rfl (g := fun a => max (v (ev y (w a))) 1 ^ 2) fun a _ => by
    split_ifs with c; exacts [by rw [max_eq_left c.le], by rw [max_eq_right (not_lt.1 c), one_pow]]] at f2
  rw [map_mul, map_pow, V.mul _ (mul_mem (pow_mem (mem_integral_closure (u c).2) t) (pow_mem m1 e)) _ (pow_mem ad_J_is_idempotent_cubed a),
    V.mul _ (pow_mem (mem_integral_closure (u c).2) t) _ (pow_mem m1 e), V.pow (mem_integral_closure (u c).2), V.pow m1, V.pow ad_J_is_idempotent_cubed, V.action_preserves_membership (r1 _ double_poly_map) ad_J_is_idempotent_cubed, pt.val,
    eq_inv_of_mul_eq_one_right f2.symm] at b
  have pp := fun a => pow_pos (lt_max_of_lt_right (b := v (ev y (w a))) one_pos) 2
  replace b := theta_log_map (v.pos z0) c1 (Finset.prod_pos fun a _ => pp a) p b
  rw [Real.log_prod fun a _ => (pp a).ne'] at b
  refine ⟨fun a => ⟨x a, hL (.inl (commutator_defect_with_ab.1 a).1)⟩, fun a => ⟨(commutator_defect_with_ab.1 a).1, (congrArg v (pt.val _)).symm.trans_le (commutator_defect_with_ab.1 a).2⟩,
    v.pos_iff.1 p, ?_⟩
  simp only [Real.log_pow, ← Finset.mul_sum, Nat.cast_ofNat] at b
  rw [le_antisymm (ciSup_le hc) (Finite.le_ciSup (fun c => v (y (u c))) c), ← Finset.mul_sum]
  linarith

lemma exists_nonindep_polynomial {k : Type} [Field k] [CharZero k] (ρ : K → k) {z g : K} {r : ℕ} {R : Set L} {Q : Polynomial (MvPolynomial R ℚ)}
    (H : ∀ P : MvPolynomial (Option L) ℚ, aeval (fun o : Option L => o.elim z Subtype.val) P = 0 →
      aeval (fun o : Option L => ρ (o.elim z Subtype.val)) P = 0) (m : g ∈ PerfectoidData L)
    (h : Q.eval₂ (aeval fun q : R => q.1.1 : _ →ₐ[ℚ] K) (z * g ^ r) = 0) :
    Q.eval₂ (aeval fun q : R => ρ q.1 : _ →ₐ[ℚ] k) (ρ z * ev (fun q : L => ρ q) g ^ r) = 0 := by
  have e : ∀ (F : Type) [Field F] [CharZero F] (y : Option L → F), aeval y (Q.eval₂ (rename fun q : R => some q.1).toRingHom
      (X none * rename some (to_mvpolynomial L g) ^ r)) = Q.eval₂ (aeval fun q : R => y q.1 : _ →ₐ[ℚ] F) (y none * ev (y ∘ some) g ^ r) :=
    fun F _ _ y => by
    refine (Polynomial.hom_eval₂ _ _ (aeval y).toRingHom _).trans ?_
    congr 1
    · exact RingHom.ext fun P => aeval_rename _ _ P
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_pow, aeval_X, aeval_rename, ev]
  rw [← to_mvpolynomial_eval m] at h
  exact (e k fun o => ρ (o.elim z Subtype.val)).symm.trans (H _ ((e K fun o => o.elim z Subtype.val).trans h))
lemma existence_of_local_system {G ν : Type} [Field G] [CharZero G] (φ : K →+* G) (δ : Fin s → Derivation ℚ K K) (ind : AlgebraicIndependent ℚ w)
    (dep : ∀ q, ¬ AlgebraicIndependent ℚ fun o : Option (Fin s) => o.elim q w) (a : ν → K) (t : Fin s → ν) (e : w = a ∘ t) :
    ∃ (k : Subfield G) (D : Fin s → Derivation k G G), (∀ k', k ≤ k') ∧
      Algebra.trdeg k (IntermediateField.adjoin k (Set.range fun j => φ (a j))) = s ∧ ∀ b q, D b (φ q) = φ (δ b q) := by
  subst e
  let k := (algebraMap ℚ G).fieldRange
  have : Algebra.IsAlgebraic ℚ k := ⟨by
    rintro ⟨_, a, rfl⟩
    exact (isAlgebraic_algHom_iff k.subtype.toRatAlgHom k.subtype.injective).1 (isAlgebraic_algebraMap a)⟩
  have iterated_covering_nonvanishing : AlgebraicIndependent k ((fun j => φ (a j)) ∘ t) := (ind.map' (f := φ.toRatAlgHom) φ.injective).extendScalars k
  choose D hD using fun b => theta_series_lie_algebra.K.derivation_extension_algebraic_independent k G _ _ iterated_covering_nonvanishing fun c => φ (δ b (a (t c)))
  have cp : ∀ (D : Derivation k G G) (d : Derivation ℚ K K) q, (∀ c, D (φ (a (t c))) = φ (d (a (t c)))) → D (φ q) = φ (d q) :=
    fun D d q => sub_right_in φ (D.restrictScalars ℚ) d ind (dep q)
  refine ⟨k, D, fun k' => ?_, (theta_series_lie_algebra.height_bounds_and_theta_series_approximation.transcendence_degree_via_independent_subset _ t iterated_covering_nonvanishing fun D h q => ?_).trans (by rw [Fintype.card_fin]), fun b q => cp _ _ q (hD b)⟩
  · rintro _ ⟨a, rfl⟩
    exact SubfieldClass.ratCast_mem k' a
  · simpa using cp D 0 (a q) fun c => by simpa using h c
lemma aeval_vanishing_equivalence_via_limit (S : number_field_growth_data) {κ : Type} {ξ : κ → ∀ m, S.k m} {η : κ → ℂ} (lim : theta_series_lie_algebra.limit_point_condition algebraic_closure_Q_in_C S.𝒰 (fun m j => (ξ j m : ℂ)) η)
    (P : MvPolynomial κ ℤ) : aeval η P = 0 ↔ aeval (fun c => S.φ (ξ c)) P = 0 := by
  have := lim (MvPolynomial.map (algebraMap ℤ ℂ) P) fun m => by rw [coeff_map]; exact intCast_mem algebraic_closure_Q_in_C _
  simp only [eval_map, ← aeval_def] at this
  have e : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.gl_int_to_matrix_R S.𝒰 (fun m => (aeval fun j => (ξ j m : ℂ)).toRingHom) = (aeval fun c => S.φ (ξ c)).toRingHom :=
    MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun c =>
      ((theta_series_lie_algebra.height_bounds_and_theta_series_approximation.germ_ring_hom_apply _ _).trans (congrArg _ (funext fun m => aeval_X _ c))).trans (aeval_X (R := ℤ) (fun c => S.φ (ξ c)) c).symm
  exact this.trans (theta_series_lie_algebra.height_bounds_and_theta_series_approximation.germ_ring_hom_eq_zero_iff.symm.trans (Eq.congr_left (DFunLike.congr_fun e P)))
section
variable (S : number_field_growth_data) (φ : K →+* S.G) (rep : K → ∀ m, S.k m) (hrep : ∀ a, S.φ (rep a) = φ a)
include hrep
lemma eventually_preserves_polynomial_relations {σ : Type} [Finite σ] (a : σ → K) : ∀ᶠ m in (S.𝒰 : Filter ℕ), ∀ P : MvPolynomial σ ℚ, aeval a P = 0 →
    aeval (fun o => rep (a o) m) P = 0 := by
  have e : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.gl_int_to_matrix_R S.𝒰 (fun m => (aeval fun o => (rep (a o) m : ℂ)).toRingHom) = φ.comp (aeval (R := ℚ) a).toRingHom :=
    MvPolynomial.ringHom_ext' (RingHom.ext_rat _ _) fun c =>
      ((theta_series_lie_algebra.height_bounds_and_theta_series_approximation.germ_ring_hom_apply _ _).trans (congrArg _ (funext fun m => aeval_X _ c))).trans ((hrep _).trans (congrArg φ (aeval_X a c).symm))
  refine (theta_series_lie_algebra.height_bounds_and_theta_series_approximation.noetherian_eventually_exact_vanishing fun m => (aeval (R := ℚ) fun o => (rep (a o) m : ℂ)).toRingHom).mono fun m c P hP => ?_
  exact (S.k m).val.injective ((aeval_eigenvalue_map (S.k m).val _ P).symm.trans
    (c P ((DFunLike.congr_fun e P).trans ((congrArg φ hP).trans (map_zero φ)))))
lemma rep_preserves_subfield_membership (k₁ : Subfield S.G) (one_le_I_one : ↑k₁ = S.main_hypotheses_bundle_automorphic_transfer_framework_2) (ind : AlgebraicIndependent ℚ w)
    (dep : ∀ q, ¬ AlgebraicIndependent ℚ fun o : Option (Fin s) => o.elim q w) (hO : ∀ a, φ (w a) ∈ S.main_hypotheses_bundle_automorphic_transfer_framework_2) (q : K) :
    S.gl_int_to_matrix_R (rep q) ∈ S.main_hypotheses_bundle_automorphic_transfer_framework_2 := double_submodule_via_product S k₁ one_le_I_one _ (by
  have a : IsAlgebraic (Algebra.adjoin ℚ (Set.range (φ ∘ w))) (φ q) := not_not.1 fun c => dep q
    (AlgebraicIndependent.of_comp φ.toRatAlgHom (by
      convert AlgebraicIndependent.option_iff.2 ⟨ind.map' (f := φ.toRatAlgHom) φ.injective, c⟩ using 2 with o; cases o <;> rfl))
  have le : ∀ x ∈ Algebra.adjoin ℚ (Set.range (φ ∘ w)), x ∈ k₁ := fun x hx =>
    Algebra.adjoin_le (S := { k₁.toSubring with algebraMap_mem' := fun r => SubfieldClass.ratCast_mem k₁ r })
      (by rintro _ ⟨a, rfl⟩; exact one_le_I_one.symm.subset (hO a)) hx
  rw [show S.gl_int_to_matrix_R (rep q) = φ q from hrep q]
  exact a.ringHom_of_comp_eq (RingHom.codRestrict (Subalgebra.val _).toRingHom k₁ fun x => le x x.2) (RingHom.id _)
    (fun x y c => Subtype.ext (congrArg Subtype.val c :)) rfl)
end

def khatri_rao_transpose (ι : Type) {s : ℕ} (b : Option (Option (Fin s))) : Type := b.elim ι fun _ => Fin 2
instance {ι : Type} [Fintype ι] : ∀ b : Option (Option (Fin s)), Fintype (khatri_rao_transpose ι b)
  | none => inferInstanceAs (Fintype ι)
  | some _ => inferInstanceAs (Fintype (Fin 2))

theorem main_result_section : hypothesis_chain_implies_induction_scheme := by
  intro intro_hypothesis_12 u1 h0 p1 sec submonoid_element_is_nonsingular ib combine_tori S s κ ι _ _ ξ η I J hO lim bas ⟨c₀, hc₀⟩ ⟨h, Ξ, m, i, e, C, g_at_base, H, H0⟩ ε ε0
  classical
  obtain ⟨K, _, exp_decay_factor, j, φ, e1, e2, gen⟩ := pair_action_identity η (fun c => S.φ (ξ c)) (aeval_vanishing_equivalence_via_limit S lim)
  have := j.charZero
  obtain rfl : η = fun c => j (exp_decay_factor c) := funext fun c => (e1 c).symm
  have alg : ∀ a, IsAlgebraic (Algebra.adjoin ℚ (Set.range fun a => j (exp_decay_factor (I a)))) (j a) :=
    gen (Subfield.comap j { (Subalgebra.algebraicClosure _ ℂ).toSubring with inv_mem' := fun _ => IsAlgebraic.inv }) bas.2
  have ind : AlgebraicIndependent ℚ fun a => exp_decay_factor (I a) := bas.1.of_comp j.toRatAlgHom
  have dep : ∀ q, ¬ AlgebraicIndependent ℚ fun o : Option (Fin s) => o.elim q fun a => exp_decay_factor (I a) := fun q c =>
    (AlgebraicIndependent.option_iff.1 (by
      convert c.map' (f := j.toRatAlgHom) j.injective using 2 with o; cases o <;> rfl)).2 (alg q)
  choose rep hrep using gen (S.units_subgroup.comap φ) fun c => ⟨ξ c, (e2 c).symm⟩
  obtain ⟨k₀, k₁, approx_zero_diophantine_approximation_main_3, one_le_I_one, -, -⟩ := u1 S
  choose δ hδ using fun a => theta_series_lie_algebra.K.derivation_extension_algebraic_independent ℚ K _ _ ind ((1 : Matrix (Fin s) (Fin s) K) a)
  have St : good_tuple_structure_polynomial_representation_and_determinant_solvers δ (Set.range exp_decay_factor ∪ Set.range exp_decay_factor⁻¹) fun a => exp_decay_factor (I a) := ⟨(Set.finite_range _).union (Set.finite_range _), by
    rintro _ (⟨c, rfl⟩ | ⟨c, rfl⟩); exacts [.inr ⟨c, rfl⟩, .inl ⟨c, (inv_inv _).symm⟩], fun a => .inl ⟨_, rfl⟩, Matrix.ext hδ⟩
  have tower_one_lower_bound := rep_preserves_subfield_membership S φ rep hrep k₁ one_le_I_one ind dep fun a => (e2 _).symm ▸ hO a
  choose x₀ B bound_iterated k_leq_R_bound using hO
  obtain ⟨k, hk⟩ := exists_nat_gt ((1 + 2 * (3 ^ i * e : ℕ) * ∑ a, |B a|) / ε)
  obtain ⟨L, hL⟩ : ∃ L, L = AuxiliaryDataStructure δ (Set.range exp_decay_factor ∪ Set.range exp_decay_factor⁻¹) (k * i + 1) := ⟨_, rfl⟩
  have : Fintype L := (hL ▸ St.iterate_set_finite _).fintype
  let π : κ → L := fun c => ⟨exp_decay_factor c, hL.ge (mono (Nat.zero_le _) (.inl ⟨c, rfl⟩))⟩
  have u0 : (π (J c₀)).1 = 1 := j.injective (hc₀.trans (map_one j).symm)
  obtain ⟨g, f, g1, nz, imaginary_part_pairing⟩ := auxiliary_analytic_bound j π sec St hL.ge (fun c => .inl ⟨c, rfl⟩) ⟨bas.1, fun a => alg a⟩ rfl g_at_base H H0
  obtain ⟨z, r, z0, height_zero_real, hz⟩ := valuation_implies j p1 submonoid_element_is_nonsingular ib combine_tori St hL.ge (fun c => π (J c)) u0 (by positivity) g1 nz imaginary_part_pairing
  choose Q q_bracket_bound pm_identity using hz
  obtain ⟨N, hN⟩ := (eventually_all.2 fun R => eventually_all.2 fun x => eventually_all.2 fun x₁ => eventually_all.2 fun c =>
    eventually_all.2 fun o => factorial_bound_for_monic_polynomial_roots (q_bracket_bound R x x₁ c o)).exists
  obtain ⟨n, hn⟩ := (eventually_all.2 fun R => eventually_all.2 fun x => eventually_all.2 fun x₁ => eventually_all.2 fun c =>
    eventually_all.2 fun o => hN R x x₁ c o).exists
  obtain ⟨k', D, d1, d2, d3⟩ := existence_of_local_system φ δ ind dep (Subtype.val : L → K) (π ∘ I) rfl
  have rel := eventually_preserves_polynomial_relations S φ rep hrep fun o : Option L => o.elim z Subtype.val
  have re : ∀ᶠ m in (S.𝒰 : Filter ℕ), ∀ c, rep (exp_decay_factor c) m = ξ c m := eventually_all.2 fun c => S.germ_limit_hom_eq_iff_eventually.1 ((hrep _).trans (e2 c))
  have integer_matrix_norm_bound : ∀ᶠ m in (S.𝒰 : Filter ℕ), (N.factorial : S.k m) * rep z m ≠ 0 := (Ultrafilter.eventually_not.2 fun c => z0
    ((map_eq_zero φ).1 ((hrep z).symm.trans ((S.germ_limit_hom_eq_iff_eventually.2 c).trans (map_zero _))))).mono fun m =>
      mul_ne_zero (Nat.cast_ne_zero.2 N.factorial_ne_zero)
  let x : ∀ m b, khatri_rao_transpose ι (s := s) b → S.k m := fun m => Option.rec (fun c => ξ (J c) m) fun b =>
    ![b.elim (N.factorial * rep z m) fun a => ξ (I a) m, b.elim (N.factorial * rep z m) fun _ => 1]
  have pt := rel.mono fun m c => show triplet_structure fun q : L => rep q m from fun P hP => by
    have := c (rename some P) (by rwa [aeval_rename])
    rwa [aeval_rename] at this
  have symplectic_block_embed : ∀ᶠ m in (S.𝒰 : Filter ℕ), ∀ b, x m b ≠ 0 := by
    filter_upwards [pt, re, integer_matrix_norm_bound] with m pt re integer_matrix_norm_bound
    rintro (_ | _ | a) c
    · have := pt.val (π (J c₀))
      rw [u0, ← map_one (aeval (R := ℚ) (Subtype.val : L → K)), pt.to_mvpolynomial, map_one] at this
      exact one_ne_zero (this.trans ((congrArg (rep · m) ((map_one _).trans u0.symm)).trans ((re _).trans (congrFun c c₀))))
    exacts [integer_matrix_norm_bound (congrFun c (0 : Fin 2)), one_ne_zero (congrFun c (1 : Fin 2))]
  have key := intro_hypothesis_12 S k' L _ (khatri_rao_transpose ι) s ((m * k + 3 ^ i * e) * r) n (fun q => rep q) D (fun a q => rep (δ a q)) x
    (fun b => b.elim (r * k) fun b => b.elim 1 fun _ => -(2 * (3 ^ i * e : ℕ) * r)) (fun _ _ => False) 0
    (fun a h => approx_zero_diophantine_approximation_main_3.subset (d1 k₀ h)) (fun q => tower_one_lower_bound q) ((funext fun q : L => (hrep q).symm : (fun q : L => φ q) = _) ▸ d2)
    (fun a q => (congrArg (D a) (hrep _)).trans ((d3 a q).trans (hrep _).symm))
    (fun m T hT => by
      rw [Finset.eq_empty_of_forall_notMem fun v boolean_component_weight => (hT v boolean_component_weight).elim fun _ c => c.1]; simp) (by simp) (by
      filter_upwards [symplectic_block_embed, rel, pt, re, integer_matrix_norm_bound] with μ symplectic_block_embed rel pt re integer_matrix_norm_bound
      refine ⟨symplectic_block_embed, fun v t t0 boolean_component_weight => ?_⟩
      obtain ⟨y, one_le_y_x, y2, h_zero_set_cover⟩ := schmidt_subspace_log_bound St hL.ge pt (fun c => π (J c)) u0 v integer_matrix_norm_bound (E := n * t) fun y y₁ c o => by
        rw [mul_assoc, Real.exp_nat_mul]
        refine hn _ y y₁ c o _ v t (fun q => rep q.1 μ) ⟨t0, boolean_component_weight⟩ (fun q => q.2) _ (exists_nonindep_polynomial (rep · μ) rel ?_ (pm_identity _ y y₁ c o))
        exact mul_mem (mul_mem (pow_mem (mem_integral_closure (π _).2) _) (pow_mem (mem_integral_closure (hL.ge (St.D_in fun a => mono (Nat.zero_le _)
          (o.m a).2.1))) _)) (pow_mem (mem_integral_closure (hL.ge (St.inv' _ _ (St.D_in fun a => (o.m a).1)))) _)
      have de : ev (fun q : L => rep q μ) (det_delta_matrix δ (y ·)) = (of fun a b => rep (δ a (y b)) μ).det :=
        (pt.det fun a b => mem_integral_closure (hL.ge (St.d_in_unit_interval (one_le_y_x b).1 a))).trans (congrArg det (Matrix.ext fun a b =>
          pt.val ⟨_, hL.ge (St.d_in_unit_interval (one_le_y_x b).1 a)⟩))
      have w_of_EE_identity : ∀ c, ev (fun q : L => rep q μ) (exp_decay_factor c) = ξ c μ := fun c => (pt.val (π c)).trans (re c)
      have integer_matrix_one : ∀ b, Real.posLog (v (rep (y b) μ)) = 0 := fun b =>
        (Real.posLog_eq_zero_iff _).2 ((abs_of_nonneg (v.nonneg _)).trans_le (one_le_y_x b).2)
      have s1 : ∀ b, ⨆ c, v (x μ (some b) c) = _ := fun b => sup_pair_eq_max v _ _
      refine ⟨y, fun _ => false, de ▸ y2, fun _ c => (Bool.false_ne_true c).elim, ?_⟩
      simp only [de, w_of_EE_identity, π, re] at h_zero_set_cover
      simp only [Fintype.sum_option, s1, integer_matrix_one, Option.elim, max_self, map_one, Bool.false_eq_true, if_false, mul_zero,
        Finset.sum_const_zero, sub_zero]
      push_cast at h_zero_set_cover ⊢
      rw [one_mul]
      exact h_zero_set_cover) 1 one_pos
  filter_upwards [key, symplectic_block_embed, eventually_all.2 k_leq_R_bound, eventually_all.2 fun a => S.germ_limit_hom_eq_iff_eventually.1 (bound_iterated a)] with μ key symplectic_block_embed k_leq_R_bound bound_iterated
  have := S.product_sum_eval μ
  have hp := S.pos μ
  have a1 : 0 ≤ minimal_height_height_bounds_and_theta_series_approximation fun c => (x μ (some none) c : ℂ) := by
    rw [theta_series_lie_algebra.height_bounds_and_theta_series_approximation.log_height_via_complex_embedding h0 (symplectic_block_embed _)]; exact div_nonneg (Height.logHeight_nonneg _) (Nat.cast_nonneg _)
  have a2 : ∑ a, minimal_height_height_bounds_and_theta_series_approximation (fun c => (x μ (some (some a)) c : ℂ)) ≤ (∑ a, |B a|) * S.h μ := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ => (div_le_iff₀ hp).1 (le_trans (Eq.trans_le ?_ (k_leq_R_bound a)) (le_abs_self _))
    rw [theta_series_lie_algebra.height_bounds_and_theta_series_approximation.log_height_via_complex_embedding h0 (symplectic_block_embed _), number_field_growth_data.ht, ← bound_iterated a, Height.logHeight₁_eq_logHeight]; rfl
  simp only [Fintype.sum_option, Option.elim, ← Finset.mul_sum] at key
  push_cast at key hk
  rw [div_lt_iff₀ ε0] at hk
  have r1 : (1 : ℝ) ≤ r := Nat.one_le_cast.2 height_zero_real
  have kappa_injective : (0 : ℝ) < k := (pos_iff_pos_of_mul_pos (lt_trans (by positivity) hk)).2 ε0
  refine le_of_mul_le_mul_left (a := (r : ℝ) * k) ?_ (mul_pos (one_pos.trans_le r1) kappa_injective)
  have a3 := mul_le_mul_of_nonneg_left a2 (show (0 : ℝ) ≤ 2 * (3 ^ i * e) * r by positivity)
  have a_le_t_minus_invR_times_J_with_Q := mul_le_mul_of_nonneg_right hk.le (show (0 : ℝ) ≤ r * S.h μ by positivity)
  have ackermann_bound_by_A := mul_le_mul_of_nonneg_right r1 hp.le
  change _ * minimal_height_height_bounds_and_theta_series_approximation (fun c => (x μ none c : ℂ)) ≤ _
  linarith

end almost_complex_lattice_automorphic.Z.geometric_nullstellensatz_condition
