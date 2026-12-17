import Proofs.valuation_integral_membership
import Proofs.galois_valuation_descent

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift.main_structure_graded_algebra_evaluation_complex
open almost_complex_lattice_automorphic.cell_lifting_data.T
variable {T : structure_equiv_lift} {f : T.R} {g : T.G} {A : Subgroup T.G} {m : T.main_structure_graded_algebra_evaluation_complex} {V : ValuationSubring ℂ} {K : IntermediateField ℚ ℂ}
  {w : ValuationSubring T.Ω} {π : Matrix (Fin (T.n + 1)) m.κ ℤ} {s : m.κ → ℤ} {p : ℕ} {x x' : T.X}

theorem valuation_top_membership (a : f ∈ T.span_implies A) : f ∈ m.B ⊤ A := m.mem_B_iff_mem_Galois_and_integral.2 ⟨a, m.all_elements_integral f⟩
theorem triplet_structure.smul (h : m.triplet_structure V x) (a : g ∈ m.Γ) : m.triplet_structure V (g • x) := by
  have : ∀ f ∈ T.span_implies m.Γ, T.ev (g • x) f = T.ev x f := fun f k => by rw [← T.evaluation_invariant_under_group_action_kth_power_subalgebra_galois_action g f x, k g a]
  simpa only [triplet_structure, this _ (m.z_in_gamma_invariant _), this _ (m.integral_closure_K_mem_Galois (m.aeval_monomial_in_V V (K := ⊤) _))] using h
theorem ev_maps_into_valuation (h : ∀ i, T.ev x (m.z i) ∈ V) (a : f ∈ m.B V A) : T.ev x f ∈ V := m.valuation_ring_preserves_integrality_valuation_integral_closure_galois (T.ev x : T.R →+* ℂ) V (m.ev_preserves_valuation_on_integral_closure h) (m.mem_B_iff_mem_Galois_and_integral.1 a).2
theorem mv_to_univariate_eval_pointwise (h : ∀ i, T.ev x (m.z i) ∈ V) {a : m.A V ⊤} (k : a ∈ m.closure_transfer_across_spans V ⊤) : V.valuation (T.ev x a.1) < 1 := by
  obtain ⟨y, -, e⟩ := sequence_term ((T.ev x : T.R →+* ℂ).comp (m.A V ⊤).subtype) V fun b => m.ev_preserves_valuation_on_integral_closure h _ b.2
  exact (e a).1 ((show m.closure_transfer_across_spans V ⊤ ≤ y from Ideal.span_le.2 fun b ⟨c, l, q⟩ =>
    (e b).2 ((congrArg _ ((congrArg (T.ev x) q).trans ((T.ev x).commutes c))).trans_lt l)) k)
theorem ev_is_algebraic_dense_approximation_module_transfer (h : m.rational_point_def algebraic_closure_Q_in_C x) (f : T.R) : IsAlgebraic ℚ (T.ev x f) :=
  ((m.all_elements_integral f).map_of_comp_eq (T := algebraic_closure_Q_in_C) (((T.ev x : T.R →+* ℂ).comp (m.A ⊤ ⊤).subtype).codRestrict algebraic_closure_Q_in_C fun a => m.infl_bound_via_A
    (S := algebraic_closure_Q_in_C.toSubalgebra.toSubring.comap (T.ev x : T.R →+* ℂ)) (fun c _ => show T.ev x _ ∈ algebraic_closure_Q_in_C by rw [AlgHom.commutes]; exact c.2) h a.2)
    (T.ev x : T.R →+* ℂ) rfl).isAlgebraic.restrictScalars ℚ
theorem OpSubgroupStructure.of_card_le_r (l : m.OpSubgroupStructure A) (a : g ∈ m.Γ) (n : g ∉ A) {c : m.κ →₀ ℕ} (k : c ∈ m.χ) (Q : Ideal T.R) [i : Q.IsPrime]
    (e : ∀ b ∈ T.span_implies A, T.ρ g b - b ∈ Q) : m.monomial_two_var c ∈ Q := by
  have := m.max_distance l.op ((fun b => T.ρ g b - b) '' T.span_implies A) (Set.image_subset_iff.2 fun b r => (symplectic_structure A).sub_mem
    (m.mem_B_iff_mem_Galois_and_integral.1 (l.lift_matrix_invariance ⊤ a (valuation_top_membership r))).1 r) (symplectic_structure A).one_mem (fun x q => absurd (A.inv_mem_iff.1 (m.stabilizer_implies_membership_in_A l.op l.le (inv_mem a)
      fun b r => (rho_ev_commute g x b).symm.trans (sub_eq_zero.1 ((map_sub _ _ _).symm.trans (q _ ⟨b, r, rfl⟩))))) n) k
  rw [mul_one] at this
  exact i.radical_le_iff.2 (Ideal.span_le.2 (Set.image_subset_iff.2 e)) this
@[reducible] def integrality_transfer_through_injective_map (V : ValuationSubring ℂ) (le : A ≤ m.Γ) : Algebra (m.A V ⊤) (m.B V A) := (Subring.inclusion (m.integral_closure_top_le_B le)).toAlgebra
theorem increment_as_rel {R : Type} [CommRing R] {S S' : Subring R} (l : S ≤ S') (a : S) : Subring.inclusion l a = ⟨a.1, l a.2⟩ := rfl
theorem algebra_instance_let (le : A ≤ m.Γ) (a : m.A V ⊤) : letI := integrality_transfer_through_injective_map V le; algebraMap (m.A V ⊤) (m.B V A) a = ⟨a.1, m.integral_closure_top_le_B le a.2⟩ := increment_as_rel _ a
theorem ideal_algebra_instance_let (le : A ≤ m.Γ) {q : Ideal (m.B V A)} {a : m.A V ⊤} : letI := integrality_transfer_through_injective_map V le
    a ∈ q.under (m.A V ⊤) ↔ ⟨a.1, m.integral_closure_top_le_B le a.2⟩ ∈ q := Ideal.mem_comap
theorem OpSubgroupStructure.p_adic_main_theorem (l : m.OpSubgroupStructure A) (i : ∀ f ∈ T.span_implies m.Γ, IsIntegral (m.A V ⊤) f → f ∈ m.A V ⊤) : letI := integrality_transfer_through_injective_map V l.le
    ∃ (G : Type) (_ : Group G) (_ : Fintype G) (_ : MulSemiringAction G (m.B V A)) (_ : Algebra.IsInvariant (m.A V ⊤) (m.B V A) G)
      (_ : SMulCommClass G (m.A V ⊤) (m.B V A)) (_ : FaithfulSMul (m.A V ⊤) (m.B V A)) (q : m.Γ →* G), Function.Surjective q ∧
      (∀ g, q g = 1 ↔ g.1 ∈ A) ∧ Nat.card G = A.relIndex m.Γ ∧ ∀ (g : m.Γ) (b : m.B V A), q g • b = ⟨_, l.lift_matrix_invariance V g.2 b.2⟩ := by
  letI := integrality_transfer_through_injective_map V l.le
  obtain ⟨G, _, _, _, q, trace_zero_sl2_subalgebra, k, cd, submatrix_2⟩ := l.diophantine_union V
  refine ⟨G, inferInstance, inferInstance, inferInstance, ⟨fun b k => ⟨⟨_, i _ (fun g a => congrArg Subtype.val ((submatrix_2 ⟨g, a⟩ b).symm.trans (k _))) (m.mem_B_iff_mem_Galois_and_integral.1 b.2).2⟩, rfl⟩⟩,
    ⟨trace_zero_sl2_subalgebra.forall.2 fun g a b => ?_⟩, (faithfulSMul_iff_algebraMap_injective _ _).2 (Subring.inclusion_injective _), q, trace_zero_sl2_subalgebra, k, cd, submatrix_2⟩
  have e : q g • algebraMap (m.A V ⊤) (m.B V A) a = algebraMap (m.A V ⊤) (m.B V A) a := by
    rw [algebra_instance_let]; exact (submatrix_2 g _).trans (Subtype.ext (m.integral_closure_K_mem_Galois a.2 g g.2))
  rw [Algebra.smul_def a, Algebra.smul_def a, smul_mul', e]
theorem OpSubgroupStructure.adjoin_inverse_eval (l : m.OpSubgroupStructure A) (i : ∀ f ∈ T.span_implies m.Γ, IsIntegral (m.A V ⊤) f → f ∈ m.A V ⊤) (a : m.A V ⊤)
    (k : ∀ g (r : g ∈ m.Γ), g ∉ A → ∀ q : Ideal (m.B V A), q.IsPrime → (∀ b, ⟨_, l.lift_matrix_invariance V r b.2⟩ - b ∈ q) → ⟨_, m.integral_closure_top_le_B l.le a.2⟩ ∈ q) :
    (Localization.awayMap (Subring.inclusion (m.integral_closure_top_le_B l.le)) a).Etale ∧ (Localization.awayMap (Subring.inclusion (m.integral_closure_top_le_B l.le)) a).Finite := by
  letI := integrality_transfer_through_injective_map V l.le
  obtain ⟨G, _, _, _, _, _, _, q, trace_zero_sl2_subalgebra, o, -, submatrix_2⟩ := l.p_adic_main_theorem i
  exact away_map_etale_and_finite (G := G) a (trace_zero_sl2_subalgebra.forall.2 fun g n r j e => k g g.2 (mt (o g).2 n) r j fun b => submatrix_2 g b ▸ e b)
theorem valuation_subring_exists_for_prime (q : Ideal (m.B V A)) [q.IsPrime] : ∃ w : ValuationSubring T.Ω, ∀ b : m.B V A, T.ι b.1 ∈ w ∧
    (w.valuation (T.ι b.1) < 1 ↔ b ∈ q) := valuation_subring_from_prime_ideal_valuation_galois_descent (f := T.ι.comp (m.B V A).subtype) (local_inclusion_map_is_injective_graded_algebra_evaluation_complex.comp Subtype.val_injective) q
theorem OpSubgroupStructure.top_A (l : m.OpSubgroupStructure A) : m.frame_structure_pade_approximation_main ⊤ A := ⟨m.integral_closure_top_le_B l.le, fun c k a e => l.adjoin_inverse_eval (fun _ r _ => m.root_space_is_top r) a fun g r n q _ i => by
  obtain ⟨w, u⟩ := valuation_subring_exists_for_prime q
  obtain ⟨Q, _, j⟩ := sequence_term T.ι w fun f => m.valuation_ring_preserves_integrality_valuation_integral_closure_galois T.ι w (fun a b => (u ⟨a, m.integral_closure_top_le_B l.le b⟩).1) (m.all_elements_integral f)
  exact (u _).2.1 ((j _).1 (e ▸ l.of_card_le_r r n k Q fun b t => (j _).2 ((u _).2.2 (i ⟨b, valuation_top_membership t⟩))))⟩

namespace good_function_structure_probabilistic_independence_bounds
variable (h : m.good_function_structure_probabilistic_independence_bounds V K π s p) (hp : p.Prime)
include h
theorem p_in : (p : m.A V ⊤) ∈ m.closure_transfer_across_spans V ⊤ := valuation_lt_one_membership_valuation_integral_closure_galois (c := p) (by simpa using h.div_p_in_V.1) _ (by simp)
theorem valuation_lt_one_from_ideal (c : algebraic_closure_Q_in_C) (r) (q : Ideal (m.A V ⊤)) (n : q ≠ ⊤) (a : ⟨algebraMap algebraic_closure_Q_in_C T.R c, m.coeq_mem_span r⟩ ∈ q) : V.valuation (c : ℂ) < 1 :=
  by_contra fun z => n (q.eq_top_of_isUnit_mem a (.of_mul_eq_one ⟨_, m.coeq_mem_span (c := c⁻¹) (by simpa using inv_mem' V z)⟩
    (Subtype.ext ((map_mul _ _ _).symm.trans (by rw [mul_inv_cancel₀ fun e => z (by simp [e]), map_one]; rfl)))))
theorem exists_group_element_scaling (l : m.OpSubgroupStructure A) (c : m.congruent_mod_n V m.Γ x x') : ∃ g ∈ m.Γ, m.congruent_mod_n V A (g • x) x' := by
  let e (x : T.X) (a : m.triplet_structure V x) := (IsLocalRing.residue V).comp (((T.ev x : T.R →+* ℂ).comp (m.B V A).subtype).codRestrict V
    fun b => ev_maps_into_valuation a.1 b.2)
  have k : ∀ a b : V, IsLocalRing.residue V a = IsLocalRing.residue V b ↔ V.valuation ((a : ℂ) - b) < 1 := fun a b =>
    Ideal.Quotient.eq.trans (V.valuation_lt_one_iff _)
  obtain ⟨g, a, r⟩ := l.conj V (.id _) (e x c.1) (e x' c.2.1) (by rintro _ rfl; simp) fun b r =>
    ⟨b, rfl, ((k _ _).2 (c.2.2 b.1 (m.mem_B_iff_mem_Galois_and_integral.2 ⟨r, (m.mem_B_iff_mem_Galois_and_integral.1 b.2).2⟩))).symm⟩
  exact ⟨_, inv_mem a, c.1.smul (inv_mem a), c.2.1, fun b t => rho_ev_commute g x b ▸ (k _ _).1 (r ⟨b, t⟩).symm⟩
include hp
theorem power_times_element_in_B (a : f ∈ T.span_implies A) : ∃ n : ℕ, (p : T.R) ^ n * f ∈ m.B V A :=
  (h.den hp f).imp fun _ i => m.mem_B_iff_mem_Galois_and_integral.2 ⟨(symplectic_structure A).mul_mem (pow_mem (natCast_mem _ p) _) a, i⟩
theorem span_le_of_mem (q : Ideal (m.A V ⊤)) [i : q.IsPrime] (a : (p : m.A V ⊤) ∈ q) : m.closure_transfer_across_spans V ⊤ ≤ q := Ideal.span_le.2 fun b ⟨c, l, e⟩ => by
  have p0 : (p : algebraic_closure_Q_in_C) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  obtain ⟨n, r⟩ := valuation_power_decay hp V h.div_p_in_V.1 (isAlgebraic_nat p) (mem_algebraicClosure_iff.1 c.2) (Nat.cast_ne_zero.2 hp.ne_zero) l
  refine i.mem_of_pow_mem n (q.mem_of_dvd ⟨⟨_, m.coeq_mem_span (c := c ^ n / p) ((V.valuation_le_one_iff _).1 (by
    simpa using div_le_one_of_le₀ r.le zero_le))⟩, Subtype.ext ?_⟩ a)
  rw [Subring.coe_pow, e, ← map_pow, ← congrArg (algebraMap algebraic_closure_Q_in_C T.R) (mul_div_cancel₀ (c ^ n) p0), map_mul, map_natCast]; rfl
theorem of_card_le_r (o : A ∈ T.Op) (le : A ≤ m.Γ) (e : m.frame_structure_pade_approximation_main V A) (a : g ∈ m.Γ) (c : m.congruent_mod_n V A (g • x) x) : g ∈ A := by
  obtain ⟨l, e⟩ := e
  obtain ⟨d, k, u⟩ := c.2.1.2
  have z : ∀ f ∈ m.A V ⊤, T.ev (g • x) f = T.ev x f := fun f k => by rw [← T.evaluation_invariant_under_group_action_kth_power_subalgebra_galois_action g f x, m.integral_closure_K_mem_Galois k g a]
  let φ (x : T.X) (a : m.triplet_structure V x) := ((T.ev x : T.R →+* ℂ).comp (m.B V A).subtype).codRestrict V fun b => ev_maps_into_valuation a.1 b.2
  let t := Subring.inclusion l ⟨_, m.aeval_monomial_in_V V d⟩
  have u1 : IsUnit (φ x c.2.1 t) := (V.valuation_eq_one_iff _).2 u
  have double_submodule_via_product : IsUnit (φ _ c.1 t) := (V.valuation_eq_one_iff _).2 ((congrArg _ (z _ (m.aeval_monomial_in_V V d))).trans u)
  have := injectivity_via_ideal_separation (etale_composition_from_away_map (e d k ⟨_, m.aeval_monomial_in_V V d⟩ rfl).1) _ (IsLocalRing.maximalIdeal.isMaximal V).ne_top
    (IsLocalization.Away.lift t double_submodule_via_product) (IsLocalization.Away.lift t u1) (by
      rw [← RingHom.comp_assoc, ← RingHom.comp_assoc, IsLocalization.Away.lift_comp, IsLocalization.Away.lift_comp]
      exact RingHom.ext fun b => Subtype.ext (z (Subring.inclusion l b).1 (by rw [increment_as_rel]; exact b.2))) fun b => Ideal.Quotient.eq.1 (RingHom.congr_fun (IsLocalization.ringHom_ext
        (j := (Ideal.Quotient.mk _).comp _) (k := (Ideal.Quotient.mk _).comp _) (.powers t) (by
      rw [RingHom.comp_assoc, RingHom.comp_assoc, IsLocalization.Away.lift_comp, IsLocalization.Away.lift_comp]
      exact RingHom.ext fun b => Ideal.Quotient.eq.2 ((V.valuation_lt_one_iff _).2 (c.2.2 b.1 b.2)))) b)
  refine m.stabilizer_implies_membership_in_A (x := x) o le a fun f r => ?_
  obtain ⟨n, q⟩ := h.power_times_element_in_B hp r
  have := RingHom.congr_fun this (algebraMap (m.B V A) _ ⟨_, q⟩)
  rw [IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq] at this
  replace this : T.ev (g • x) (p ^ n * f) = T.ev x (p ^ n * f) := congrArg Subtype.val this
  simpa [hp.ne_zero] using this
theorem valuation_criterion_for_membership (l : m.OpSubgroupStructure A) (u : ∀ g ∈ m.Γ, ∀ w, m.height_bound_system V w → (∀ b ∈ m.B V A, w.valuation (T.ι (T.ρ g b - b)) < 1) → g ∈ A) :
    m.frame_structure_pade_approximation_main V A := by
  letI := integrality_transfer_through_injective_map V l.le
  haveI := h.p_prime_in_ring
  obtain ⟨G, _, _, _, _, _, _, κ, trace_zero_sl2_subalgebra, one_le_I_one, -, submatrix_2⟩ := l.p_adic_main_theorem fun _ => h.action_preserves_membership
  haveI := Algebra.IsInvariant.isIntegral (m.A V ⊤) (m.B V A) G
  have u' : ∀ (g : m.Γ) (r : Ideal (m.B V A)), r.IsPrime → r.under (m.A V ⊤) = m.closure_transfer_across_spans V ⊤ →
      (∀ b, κ g • b - b ∈ r) → g.1 ∈ A := fun g r _ e i => by
    obtain ⟨w, k⟩ := valuation_subring_exists_for_prime r
    exact u g g.2 w (fun a => ⟨(k ⟨_, m.integral_closure_top_le_B l.le a.2⟩).1, (k ⟨_, m.integral_closure_top_le_B l.le a.2⟩).2.trans (by rw [← e, ideal_algebra_instance_let])⟩) fun b t =>
      (k _).2.2 (submatrix_2 g _ ▸ i ⟨b, t⟩ :)
  choose t t1 t2 using fun g : G => show ∃ t ∉ m.closure_transfer_across_spans V ⊤, g ≠ 1 →
      t ∈ (Ideal.span (Set.range fun b : m.B V A => g • b - b)).under (m.A V ⊤) by
    by_contra! k
    obtain ⟨g, rfl⟩ := trace_zero_sl2_subalgebra g
    obtain ⟨r, a, b, c⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (m.closure_transfer_across_spans V ⊤) _ fun t z => by_contra fun n => (k t n).2 z
    exact (k 1 ((Ideal.ne_top_iff_one _).1 h.p_prime_in_ring.ne_top)).1 ((one_le_I_one g).2
      (u' g r b c fun b => a (Ideal.subset_span ⟨b, rfl⟩)))
  have sum_bounded_by_next_growth : ∏ g, t g ∉ m.closure_transfer_across_spans V ⊤ := fun z => let ⟨g, _, z⟩ := h.p_prime_in_ring.prod_mem_iff.1 z; t1 g z
  refine ⟨m.integral_closure_top_le_B l.le, fun c k a e => l.adjoin_inverse_eval (fun _ => h.action_preserves_membership) a fun g r n q hq i => by_contra fun z => ?_⟩
  have g_at_base : ∀ g (r : g ∈ m.Γ), g ∉ A → ∀ q : Ideal (m.B V A), q.IsPrime → (∀ b, ⟨_, l.lift_matrix_invariance V r b.2⟩ - b ∈ q) →
      (p : m.A V ⊤) ∈ q.under _ ∨ a ∈ q.under _ := fun g r n q _ i => or_iff_not_imp_left.2 fun z => by
    obtain ⟨w, v⟩ := valuation_subring_exists_for_prime q
    have p1 : w.valuation (T.ι p) = 1 := (unit_mul_mem_iff w (v p).1).2 (mt (v p).2.1 (by simpa [Ideal.mem_comap] using z))
    obtain ⟨Q, j, o⟩ := sequence_term T.ι w fun f => by
      obtain ⟨N, d⟩ := h.den hp f
      have := (w.valuation_le_one_iff _).2 (m.valuation_ring_preserves_integrality_valuation_integral_closure_galois T.ι w (fun a b => (v ⟨a, m.integral_closure_top_le_B l.le b⟩).1) d)
      rwa [map_mul, map_mul, map_pow, map_pow, p1, one_pow, one_mul, w.valuation_le_one_iff] at this
    refine (ideal_algebra_instance_let l.le).2 <| (v ⟨_, m.integral_closure_top_le_B l.le a.2⟩).2.1 ((o _).1 (e.symm.subst (motive := (· ∈ Q)) (l.of_card_le_r r n k Q fun b t => ?_)))
    obtain ⟨N, d⟩ := h.power_times_element_in_B hp t
    refine (j.mem_or_mem ?_).resolve_left fun z : (p : T.R) ^ N ∈ Q => ((o _).1 (j.mem_of_pow_mem N z)).ne p1
    simpa [mul_sub] using (o _).2 ((v _).2.2 (i ⟨_, d⟩))
  have sq := h.span_le_of_mem hp (q.under (m.A V ⊤)) ((g_at_base g r n q hq i).resolve_right (mt (ideal_algebra_instance_let l.le).1 z))
  obtain ⟨N, b, prime_bound⟩ := h.gen.2 c k
  let J (I : Fin (T.n + 1) → m.κ) : m.A V ⊤ := ⟨_, mul_mem (m.z_in_A_V_K V (I 0)) (m.integral_closure_K_le_top (h.gen.1 I))⟩
  obtain ⟨I, hI⟩ : ∃ I, algebraMap _ (m.B V A) (J I) ∉ q := by
    by_contra! w
    refine z ((ideal_algebra_instance_let l.le).1 ((Ideal.IsPrime.under (m.A V ⊤) q).mem_of_pow_mem (r := a) N ?_))
    rw [show a ^ N = ∑ I, ⟨_, m.integral_closure_K_le_top (b I).2⟩ * J I from Subtype.ext (by simp [J, e, prime_bound])]
    exact sum_mem fun I _ => Ideal.mul_mem_left _ _ (Ideal.mem_comap.2 (w I))
  obtain ⟨y, one_le_y_x, y2, h_zero_set_cover⟩ := tale_prime_lifting_with_automorphism (B := m.B V A) (Subring.inclusion (m.le_A_V_K V)) (fun b => ⟨_, m.z_in_A_V_K V (I b)⟩) (a * J I) p (∏ g, t g)
    (m.closure_transfer_across_spans V ⊤) q (h.etale_and_subring ⊤ le_top c k I _ _ _ (congrArg (· * _) e) fun _ => rfl)
    (l.adjoin_inverse_eval (fun _ => h.action_preserves_membership) _ fun g r n q hq i => (ideal_algebra_instance_let l.le).1 <| (g_at_base g r n q hq i).elim (Ideal.mul_mem_right _ _)
      fun z => Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ z)).1
    (l.adjoin_inverse_eval (fun _ => h.action_preserves_membership) _ fun g r n q _ i => (ideal_algebra_instance_let l.le).1 <| (q.under (m.A V ⊤)).mul_mem_right _ (Ideal.prod_mem _ (Finset.mem_univ _)
      (Ideal.comap_mono (Ideal.span_le.2 (Set.range_subset_iff.2 fun b => by rw [submatrix_2]; exact i b)) (t2 (κ ⟨g, r⟩) (mt (one_le_I_one _).1 n))))).1
    (Nat.cast_ne_zero.2 hp.ne_zero) (fun z => sum_bounded_by_next_growth (z ▸ zero_mem _)) (fun w => (hq.mem_or_mem ((map_mul _ _ _).subst (motive := (· ∈ q)) w)).elim z hI)
    (fun n j b ⟨d, w⟩ => by
      have p0 : (p : T.R) ^ n * ((p ^ n : algebraic_closure_Q_in_C)⁻¹ • b.1) = b.1 := by
        rw [← map_natCast (algebraMap algebraic_closure_Q_in_C T.R), ← map_pow, ← Algebra.smul_def, smul_inv_smul₀ (by simp [hp.ne_zero])]
      refine ⟨⟨_, m.mem_B_iff_mem_Galois_and_integral.2 ⟨(symplectic_structure A).smul_mem (m.mem_B_iff_mem_Galois_and_integral.1 b.2).1 _, h.approx_norm fun v o => ?_⟩⟩, Subtype.ext (by simpa using p0.symm)⟩
      have : (∏ g, t g).1 ^ j * ((p ^ n : algebraic_closure_Q_in_C)⁻¹ • b.1) = d.1 := mul_left_cancel₀ (pow_ne_zero n (Nat.cast_ne_zero.2 hp.ne_zero)) (by
        rw [algebra_instance_let, map_natCast] at w; rw [mul_left_comm, p0]; exact congrArg Subtype.val w)
      have := (v.valuation_le_one_iff _).2 (this ▸ o.int (m.mem_B_iff_mem_Galois_and_integral.1 d.2).2)
      rwa [map_mul, map_mul, map_pow, map_pow, o.lift_mul_invariance sum_bounded_by_next_growth, one_pow, one_mul, v.valuation_le_one_iff] at this)
    (Ideal.span_mono fun b ⟨d, v, w⟩ => ⟨⟨b.1, d, ⟨(V.valuation_le_one_iff _).1 v.le, trivial⟩, w.symm⟩, Ideal.mem_comap.1 (sq (valuation_lt_one_membership_valuation_integral_closure_galois v b w)), rfl⟩) (by
      rintro ⟨_, d, v, rfl⟩ w
      exact valuation_lt_one_membership_valuation_integral_closure_galois (h.valuation_lt_one_from_ideal d v.1 (q.under _) (Ideal.comap_ne_top _ hq.ne_top) (Ideal.mem_comap.2 w)) _ rfl)
  exact n (u' ⟨g, r⟩ y one_le_y_x y2 (h_zero_set_cover (MulSemiringAction.toAlgEquiv _ _ (κ ⟨g, r⟩)) fun b => by
    rw [MulSemiringAction.toAlgEquiv_apply, submatrix_2]; exact i b))
theorem fixed_point_membership (l : m.OpSubgroupStructure A) (a : g ∈ m.Γ) (e : ∀ b ∈ m.B V A, T.ρ g b = b) : g ∈ A := by_contra fun n => by
  obtain ⟨x, -, c, k, u⟩ := h.Z_F_family
  have := l.of_card_le_r a n k ⊥ fun b t => by
    obtain ⟨N, d⟩ := h.power_times_element_in_B hp t
    simpa [hp.ne_zero, sub_eq_zero] using e _ d
  simp [show m.monomial_two_var c = 0 from this] at u
theorem split (le : A ≤ m.Γ) (u : m.height_bound_system V w) (b : f ∈ m.B V A) (n : f ≠ 0) : ∃ c : algebraic_closure_Q_in_C, (c : ℂ) ∈ V ∧ ∃ s ∈ m.B V A, ∃ r ∈ m.B V A,
    w.valuation (T.ι s) = 1 ∧ w.valuation (T.ι r) = 1 ∧ s * f = algebraMap algebraic_closure_Q_in_C T.R c * r := by
  obtain ⟨c, e⟩ := h.val u (T.ι f)
  have c0 := e ▸ (map_ne_zero w.valuation).2 ((map_ne_zero_iff _ local_inclusion_map_is_injective_graded_algebra_evaluation_complex).2 n)
  obtain ⟨s, s1, r, r1, v, q⟩ := h.unit_avoidance_subset le u (m.mem_B_iff_mem_Galois_and_integral.1 b).1 ((symplectic_structure A).algebraMap_mem c) (fun z => c0 (by simp [z]))
    ((w.valuation_le_one_iff _).1 (by rw [map_div₀, e, div_self c0]))
  refine ⟨c, (u.ring_hom_agreement_on_vanishing_elements c).1 ((w.valuation_le_one_iff _).1 (e ▸ (w.valuation_le_one_iff _).2 (u.int (m.mem_B_iff_mem_Galois_and_integral.1 b).2))), s, s1, r, r1, v,
    mul_right_cancel₀ c0 ?_, q.trans (mul_comm _ _)⟩
  rw [← map_mul, ← map_mul, ← q, map_mul, map_mul, v, e]
theorem to_witness (l : m.OpSubgroupStructure A) (n : ¬ p ∣ A.relIndex m.Γ) : m.frame_structure_pade_approximation_main V A := h.valuation_criterion_for_membership hp l fun g a w u i => h.fixed_point_membership hp l a fun b t => by
  letI := integrality_transfer_through_injective_map V l.le
  obtain ⟨G, _, _, _, _, _, _, κ, -, -, cd, submatrix_2⟩ := l.p_adic_main_theorem fun _ => h.action_preserves_membership
  obtain ⟨q, _, e⟩ := u.exists_commute A
  refine congrArg Subtype.val ((submatrix_2 ⟨g, a⟩ ⟨b, t⟩).symm.trans <| cell_lifting_data.T.to_witness (G := q.inertia G) q (fun g b => g.2 b) (fun z => ((e _).1 z).ne
    ((congrArg _ (map_natCast (T.ι.comp (m.B V A).subtype) _)).trans (valuation_of_coprime_natural_number_valuation_galois_descent w hp (by simpa using (u p).2.2 h.p_in)
      fun d => n (cd ▸ d.trans (Subgroup.card_subgroup_dvd_card _))))) (fun b z => ?_)
    ⟨κ ⟨g, a⟩, fun b => by rw [submatrix_2]; exact (e _).2 (i b.1 b.2)⟩ ⟨b, t⟩)
  obtain ⟨c, v, s, s1, r, r1, s2, r2, k⟩ := h.split hp l.le u b.2 fun q => z (Subtype.ext q)
  exact ⟨algebraMap (m.A V ⊤) _ ⟨_, m.coeq_mem_span v⟩, ⟨s, s1⟩, ⟨r, r1⟩, fun g => smul_algebraMap g.1 _, fun z => ((e _).1 z).ne s2,
    fun z => ((e _).1 z).ne r2, Subtype.ext k⟩
theorem star (l : m.OpSubgroupStructure A) (etale_and_subring : m.frame_structure_pade_approximation_main V A) {σ : ℂ ≃+* ℂ} {Φ : T.R ≃+* T.R} (property_embedding_monotone_in_R : T.approximation_property_teichmuller_lift_congruence σ Φ) (iterated_f_final_property : matrix_quadratic_form_bounds.number_theoretic_transfer.valuation_ring_contraction V σ)
    (z : ∀ i, Φ (m.z i) = m.z i) (co : ∀ f ∈ T.span_implies A, ∀ g ∈ m.Γ, Φ (T.ρ g f) = T.ρ g (Φ f)) (c : m.triplet_structure V x) (r : m.rational_point_def algebraic_closure_Q_in_C x)
    (mv : T.projector_pair_structure σ Φ A x x) (b : f ∈ m.B V A) : Φ f ∈ m.B V A ∧ (∀ w, m.height_bound_system V w → w.valuation (T.ι (Φ f - f)) < 1) ∧
      ∀ x, m.triplet_structure V x → V.valuation (T.ev x (Φ f - f)) < 1 := by
  letI := integrality_transfer_through_injective_map V l.le
  obtain ⟨G, _, _, _, _, _, _, κ, trace_zero_sl2_subalgebra, o, -, submatrix_2⟩ := l.p_adic_main_theorem fun _ => h.action_preserves_membership
  have k : ∀ a : algebraic_closure_Q_in_C, (a : ℂ) ∈ V → ∃ d : algebraic_closure_Q_in_C, V.valuation (d : ℂ) < 1 ∧ Φ (algebraMap algebraic_closure_Q_in_C T.R a) = algebraMap algebraic_closure_Q_in_C T.R (a + d) := fun a v =>
    ⟨⟨σ a, mem_algebraicClosure_iff.2 (matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.algebraic_preserved_under_ring_map σ.toRingHom (mem_algebraicClosure_iff.1 a.2))⟩ - a,
      iterated_f_final_property _ (mem_algebraicClosure_iff.1 a.2) v, ev_eq_implies_f_eq_f fun x => by rw [property_embedding_monotone_in_R.1, add_sub_cancel, AlgHom.commutes]; rfl⟩
  have threshold_k : ∀ a ∈ m.A V ⊤, Φ a ∈ m.A V ⊤ := m.infl_bound_via_A (S := (m.A V ⊤).comap Φ.toRingHom) (fun a v => show Φ _ ∈ m.A V ⊤ by
    obtain ⟨d, l, e⟩ := k a v
    rw [e]; exact m.coeq_mem_span (add_mem v ((V.valuation_le_one_iff _).1 l.le))) fun i => show Φ _ ∈ m.A V ⊤ by rw [z]; exact m.z_in_A_V_K V i
  have finite_intersection_property : ∀ f ∈ m.B V A, Φ f ∈ m.B V A := fun f b => m.mem_B_iff_mem_Galois_and_integral.2 ⟨fun g a => by
    rw [← co f (m.mem_B_iff_mem_Galois_and_integral.1 b).1 g (l.le a), (m.mem_B_iff_mem_Galois_and_integral.1 b).1 g a], m.integral_maps_forward Φ.toRingHom (fun a t =>
      isIntegral_algebraMap (x := (⟨_, threshold_k a t⟩ : m.A V ⊤))) (m.mem_B_iff_mem_Galois_and_integral.1 b).2⟩
  obtain ⟨Ψ, approximation_bound_3⟩ : ∃ Ψ : m.B V A →+* m.B V A, ∀ b, (Ψ b).1 = Φ b := ⟨Φ.toRingHom.restrict _ _ finite_intersection_property, fun _ => rfl⟩
  obtain ⟨w, u⟩ := h.exists_valuation
  obtain ⟨q, _, e⟩ := u.exists_commute A
  obtain ⟨d, _, e'⟩ := prime_ideal_from_valuation (A := A) c.1
  have matrix_right_inverse : ∀ (g : G) b, Ψ (g • b) = g • Ψ b := trace_zero_sl2_subalgebra.forall.2 fun g b => Subtype.ext (by
    simp only [submatrix_2, approximation_bound_3]; exact co _ (m.mem_B_iff_mem_Galois_and_integral.1 b.2).1 g g.2)
  have matrix_left_inverse : ∀ a : m.A V ⊤, Ψ (algebraMap _ _ a) - algebraMap _ _ a ∈ q := fun a => by
    obtain ⟨a', t, v⟩ := m.infl_bound_via_A (S := (((Ideal.Quotient.mk q).comp Ψ).eqLocus (Ideal.Quotient.mk q)).map (m.B V A).subtype)
      (fun a v => ⟨⟨_, m.integral_closure_top_le_B l.le (m.coeq_mem_span v)⟩, Ideal.Quotient.eq.2 ((e _).2 (by
        obtain ⟨d, l, e⟩ := k a v
        simpa [approximation_bound_3, e] using (u.valuation_lt_one_algebra_map_iff_valuation_integral_element_comap d).2 l)), rfl⟩)
      (fun i => ⟨⟨_, m.integral_closure_top_le_B l.le (m.z_in_A_V_K V i)⟩, congrArg (Ideal.Quotient.mk q) (Subtype.ext ((approximation_bound_3 _).trans (z i))), rfl⟩) a.2
    rw [← (Subtype.ext v : a' = algebraMap _ _ a)]
    exact Ideal.Quotient.eq.1 t
  have unit_shift_lemma : ∀ g : G, (∀ b, g • b - b ∈ d) → g = 1 := trace_zero_sl2_subalgebra.forall.2 fun g i => (o g).2 (A.inv_mem_iff.1 (h.of_card_le_r hp l.op l.le etale_and_subring
    (inv_mem g.2) ⟨c.smul (inv_mem g.2), c, fun b t => by simpa [submatrix_2, rho_ev_commute] using (e' _).1 (i ⟨b, t⟩)⟩))
  have pair_four_eq_neg_2 : ∀ b, Ψ b - b ∈ d := fun b => (e' _).2 (by
    simpa [approximation_bound_3, mv _ (m.mem_B_iff_mem_Galois_and_integral.1 b.2).1] using iterated_f_final_property _ (ev_is_algebraic_dense_approximation_module_transfer r _) (ev_maps_into_valuation c.1 b.2))
  have key : ∀ y : Ideal (m.B V A), y.IsPrime → m.closure_transfer_across_spans V ⊤ ≤ y.under _ → ⟨_, sub_mem (finite_intersection_property f b) b⟩ ∈ y := fun y _ t => by
    rw [show (⟨_, sub_mem (finite_intersection_property f b) b⟩ : m.B V A) = Ψ ⟨f, b⟩ - ⟨f, b⟩ from Subtype.ext (by simp [approximation_bound_3])]
    exact cell_lifting_data.T.star (A := m.A V ⊤) q d y (fun a t => (ideal_algebra_instance_let l.le).2 ((e' _).2 (mv_to_univariate_eval_pointwise c.1 ((u a).2.1 ((e _).1 ((ideal_algebra_instance_let l.le).1 t))))))
      (fun a v => t ((u a).2.1 ((e _).1 ((ideal_algebra_instance_let l.le).1 v)))) Ψ matrix_right_inverse matrix_left_inverse unit_shift_lemma pair_four_eq_neg_2 ⟨f, b⟩
  refine ⟨finite_intersection_property f b, fun w u => ?_, fun x c => ?_⟩
  · obtain ⟨y, i, e⟩ := u.exists_commute A
    exact (e _).1 (key y i fun a t => (ideal_algebra_instance_let l.le).2 ((e _).2 ((u a).2.2 t)))
  · obtain ⟨y, i, e⟩ := prime_ideal_from_valuation (A := A) c.1
    exact (e _).1 (key y i fun a t => (ideal_algebra_instance_let l.le).2 ((e _).2 (mv_to_univariate_eval_pointwise c.1 t)))
end good_function_structure_probabilistic_independence_bounds

end almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift.main_structure_graded_algebra_evaluation_complex
