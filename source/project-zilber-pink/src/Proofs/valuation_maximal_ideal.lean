import Proofs.valuation_maximal_adjoin

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace almost_complex_lattice_automorphic.arithmetic_galois_representation_data.e_base_sequence
open Set Function almost_complex_lattice_automorphic.existence_large_set MvPolynomial structure_equiv_lift Matrix
open Filter hiding map map_map map_id map_injective
open Algebra (adjoin subset_adjoin adjoin_le)
variable {T : structure_equiv_lift} (m : T.main_structure_graded_algebra_evaluation_complex) {V : ValuationSubring ℂ} {K : IntermediateField ℚ ℂ}

scoped instance : IsAlgClosed algebraic_closure_Q_in_C := (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed
def is_O_at_point (V : ValuationSubring ℂ) (K : IntermediateField ℚ ℂ) : Subring algebraic_closure_Q_in_C :=
  (V.toSubring ⊓ K.toSubalgebra.toSubring).comap (algebraMap algebraic_closure_Q_in_C ℂ)
theorem vanishing_set_closure (s : Set T.R) (f : T.R) : f ∈ Subring.closure ((T.ring_hom_agreement_on_vanishing_elements V K : Set T.R) ∪ s) ↔ f ∈ adjoin (is_O_at_point V K) s := by
  rw [Algebra.mem_adjoin_iff, show (T.ring_hom_agreement_on_vanishing_elements V K : Set T.R) = range (algebraMap (is_O_at_point V K) T.R) from
    Set.ext fun _ => ⟨fun ⟨a, u, e⟩ => ⟨⟨a, u⟩, e⟩, fun ⟨a, e⟩ => ⟨a.1, a.2, e⟩⟩]
theorem eventual_property_implies_finite_dim_extension {P : Subring algebraic_closure_Q_in_C → Prop} (h : ∀ᶠ O in eigenframe_def algebraic_closure_Q_in_C, P O) : ∃ K₀ : IntermediateField ℚ ℂ, FiniteDimensional ℚ K₀ ∧
    (∀ K, K₀ ≤ K → P (is_O_at_point ⊤ K)) ∧ holds_for_all_large_primes_def fun _ V => ∀ K, K₀ ≤ K → P (is_O_at_point V K) := by
  obtain ⟨E, u⟩ := filter_finite_witness h
  have := (IsFractionRing.comap_isAlgebraic_iff (A := ℤ) (K := ℚ) (C := algebraic_closure_Q_in_C)).2 inferInstance
  obtain ⟨N, n0, hN⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ E
  have k := fun a (v : a ∈ E) => IntermediateField.subset_adjoin ℚ (Subtype.val '' (E : Set algebraic_closure_Q_in_C)) ⟨a, v, rfl⟩
  refine ⟨_, IntermediateField.finiteDimensional_adjoin (forall_mem_image.2 fun a _ => a.2),
    fun K l => u _ fun a v => ⟨trivial, l (k a v)⟩, N.natAbs, Int.natAbs_pos.2 n0, fun p hp n V w K l => u _ fun a v =>
      ⟨(V.valuation_le_one_iff _).1 ?_, l (k a v)⟩⟩
  obtain ⟨b, e⟩ := (IsIntegrallyClosed.isIntegral_iff (R := V)).1 ((hN a v).algebraMap (B := ℂ)).tower_top
  obtain ⟨x, y, c⟩ := (Nat.prime_iff_prime_int.1 hp).irreducible.coprime_iff_not_dvd.2 fun d => n (Int.natCast_dvd.1 d)
  have : V.valuation (1 - x * p) = 1 := V.valuation.map_one_sub_of_lt (by
    rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right ((V.valuation_le_one_iff _).2 (intCast_mem V x)) zero_le w)
  rw [← one_mul (V.valuation _), ← this, ← map_mul, this, show (1 - x * p : ℂ) = y * N by
    exact_mod_cast sub_eq_of_eq_add' c.symm, mul_assoc, ← zsmul_eq_mul _ N, ← map_zsmul, ← e]
  exact V.valuation_le_one ((y : V) * b)
def max_bound_bounded_arithmetic_instances_3_2 (V : ValuationSubring ℂ) : Ideal (is_O_at_point V ⊤) := (IsLocalRing.maximalIdeal V).comap
  (((algebraMap algebraic_closure_Q_in_C ℂ).comp (is_O_at_point V ⊤).subtype).codRestrict V fun a => a.2.1)
theorem mem_open_unit_ball_iff_valuation_lt_one {a : is_O_at_point V ⊤} : a ∈ max_bound_bounded_arithmetic_instances_3_2 V ↔ V.valuation (a.1 : ℂ) < 1 := V.valuation_lt_one_iff _
theorem open_unit_ball_is_maximal : (max_bound_bounded_arithmetic_instances_3_2 V).IsMaximal := Ideal.isMaximal_iff.2 ⟨by simp [mem_open_unit_ball_iff_valuation_lt_one], fun J a _ n u => by
  have v : V.valuation (a.1 : ℂ) = 1 := ((V.valuation_le_one_iff _).2 a.2.1).antisymm (not_lt.1 (mt mem_open_unit_ball_iff_valuation_lt_one.2 n))
  convert J.mul_mem_left ⟨a.1⁻¹, (V.valuation_le_one_iff _).1 (by simp [v]), trivial⟩ u
  exact Subtype.ext (inv_mul_cancel₀ (show a.1 ≠ 0 from fun z => by simp [z] at v)).symm⟩
theorem generator_in_span_modular_pair_constructions {a : m.A V ⊤} : a ∈ m.closure_transfer_across_spans V ⊤ ↔ a.1 ∈ max_bound_bounded_arithmetic_instances_3_2 V • (adjoin (is_O_at_point V ⊤) (range m.z)).toSubmodule := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h using Submodule.span_induction with
    | mem _ u =>
      obtain ⟨b, u, e⟩ := u
      rw [e, Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem_smul (r := ⟨b, (V.valuation_le_one_iff _).1 u.le, trivial⟩) (n := (1 : T.R)) (mem_open_unit_ball_iff_valuation_lt_one.2 u)
        ((Subalgebra.mem_toSubmodule _).2 (one_mem _))
    | zero => exact zero_mem _
    | add _ _ _ _ u v => exact add_mem u v
    | smul a _ _ u => exact pred_mul_right ((vanishing_set_closure _ _).1 a.2) u
  obtain ⟨b, u, e⟩ := Submodule.smul_induction_on (p := fun f => ∃ b ∈ m.closure_transfer_across_spans V ⊤, b.1 = f) h (fun r u n v =>
    ⟨_, Ideal.mul_mem_right ⟨n, (vanishing_set_closure _ _).2 v⟩ _ (Ideal.subset_span (a := ⟨_, (vanishing_set_closure _ _).2 (Subalgebra.algebraMap_mem _ r)⟩)
      ⟨r.1, mem_open_unit_ball_iff_valuation_lt_one.1 u, rfl⟩), (Algebra.smul_def r n).symm⟩) fun _ _ ⟨b, u, e⟩ ⟨c, v, f⟩ => ⟨_, add_mem u v, congrArg₂ _ e f⟩
  exact Subtype.ext e ▸ u
theorem eval_monomial_eq (c : m.κ →₀ ℕ) : aeval m.z (monomial c (1 : algebraic_closure_Q_in_C)) = m.monomial_two_var c := by simp [aeval_monomial, main_structure_graded_algebra_evaluation_complex.monomial_two_var]
theorem z_mul_J_mem_adjoin (I) : m.z (I 0) * m.J I ∈ adjoin algebraic_closure_Q_in_C (range m.z) := mul_mem (subset_adjoin ⟨_, rfl⟩) ((m.full _).1 (m.congruence_vanishing_with_moment_data I))
theorem aeval_evaluation_formula (x : T.X) (P : MvPolynomial m.κ algebraic_closure_Q_in_C) : aeval (fun i => T.ev x (m.z i)) P = T.ev x (aeval m.z P) :=
  (comp_aeval_apply _ _ P).symm
theorem integral_dependence_via_adjoin {ι : Type} [Fintype ι] {f : ι → T.R} (h : ∀ i, f i ∈ adjoin algebraic_closure_Q_in_C (range m.z)) {g : T.R}
    (hg : g ∈ adjoin algebraic_closure_Q_in_C (range m.z)) (z : ∀ x, (∀ i, T.ev x (f i) = 0) → T.ev x g = 0) {c} (u : c ∈ m.χ) :
    ∃ (N : ℕ) (a : ι → T.R), (∀ i, a i ∈ adjoin algebraic_closure_Q_in_C (range m.z)) ∧ (m.monomial_two_var c * g) ^ N = ∑ i, a i * f i := by
  choose P p using fun i => eta_in_adjoin_extension.1 (h i)
  obtain ⟨G, rfl⟩ := eta_in_adjoin_extension.1 hg
  obtain ⟨N, e⟩ : monomial c 1 * G ∈ (Ideal.span (range P) ⊔ RingHom.ker (aeval (R := algebraic_closure_Q_in_C) m.z)).radical :=
    (vanishingIdeal_zeroLocus_eq_radical (K := ℂ) _).le fun w v => by
      rw [map_mul, mul_eq_zero, or_iff_not_imp_left]
      intro n
      obtain ⟨x, rfl⟩ := (m.special_mu_set w).2 ⟨⟨c, u, fun i a e => n (by
        rw [aeval_monomial]
        exact mul_eq_zero_of_right _ (Finset.prod_eq_zero a (by simp [e, Finsupp.mem_support_iff.1 a])))⟩,
        fun Q q => v Q (Ideal.mem_sup_right q)⟩
      exact (aeval_evaluation_formula m x G).trans (z x fun i => by
        rw [← p, ← aeval_evaluation_formula]; exact v _ (Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩)))
  obtain ⟨_, t, b, v, e⟩ := Submodule.mem_sup.1 e
  obtain ⟨a, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 t
  refine ⟨N, fun i => aeval m.z (a i), fun i => eta_in_adjoin_extension.2 ⟨_, rfl⟩, ?_⟩
  simpa [p, eval_monomial_eq, RingHom.mem_ker.1 v] using congrArg (aeval m.z) e.symm
theorem space_nonempty : ∃ x, (∀ i, T.ev x (m.z i) ∈ algebraic_closure_Q_in_C) := by
  obtain ⟨x⟩ : Nonempty T.X := by_contra fun n => one_ne_zero (cong_app_zero (f := 1) fun x => (n ⟨x⟩).elim)
  obtain ⟨c, u, v⟩ := ((m.special_mu_set _).1 ⟨x, rfl⟩).1
  obtain ⟨w, w_of_EE_identity, w_of_WEx_identity⟩ := scaled_y0 m.z (P := monomial c (1 : algebraic_closure_Q_in_C)) fun e => Finset.prod_ne_zero_iff.2 (fun i a => pow_ne_zero (c i) (v i a))
    (by simpa [aeval_monomial, Finsupp.prod, -Finset.prod_eq_zero_iff] using congrArg (T.ev x) e)
  obtain ⟨y, e⟩ := (m.special_mu_set fun i => w i).2 ⟨⟨c, u, fun i a e => w_of_EE_identity (by
    rw [eval_monomial]
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero a (by
      simp [show w i = 0 from Subtype.ext e, Finsupp.mem_support_iff.1 a])))⟩,
    fun Q q => (aeval_algebraMap_apply ℂ w Q).trans (by rw [show aeval w Q = 0 from w_of_WEx_identity Q q, map_zero])⟩
  exact ⟨y, fun i => congrFun e i ▸ (w i).2⟩
theorem eventually_admissic_open_conditions {x : T.X} (h : m.rational_point_def algebraic_closure_Q_in_C x) : ∀ᶠ O in eigenframe_def algebraic_closure_Q_in_C, ∀ V K, O = is_O_at_point V K → m.triplet_structure V x ∧ m.rational_point_def K x := by
  obtain ⟨c, u, v⟩ := ((m.special_mu_set _).1 ⟨x, rfl⟩).1
  refine (eventually_all.2 fun i => (eval_pair_in (⟨_, h i⟩ : algebraic_closure_Q_in_C)).and (eval_pair_in (⟨_, h i⟩ : algebraic_closure_Q_in_C)⁻¹)).mono ?_
  rintro _ a V K rfl
  refine ⟨⟨fun i => (a i).1.1, c, u, ?_⟩, fun i => (a i).1.2⟩
  simp only [main_structure_graded_algebra_evaluation_complex.monomial_two_var, Finsupp.prod, map_prod, map_pow]
  exact Finset.prod_eq_one fun i w => by
    rw [((V.valuation_le_one_iff (T.ev x (m.z i))).2 (a i).1.1).antisymm ((inv_le_one₀ (V.valuation.pos_iff.2 (v i w))).1
      ((map_inv₀ _ _).ge.trans ((V.valuation_le_one_iff (T.ev x (m.z i))⁻¹).2 (a i).2.1))), one_pow]
theorem eventually_etale_localization (I) {g : T.R} (hg : g ∈ adjoin algebraic_closure_Q_in_C (range m.z)) : ∀ᶠ O in eigenframe_def algebraic_closure_Q_in_C, ∀ V K, O = is_O_at_point V K → ∀ (a : m.A V K)
    (l : T.ring_hom_agreement_on_vanishing_elements V K ≤ m.A V K) (y : Fin (T.n + 1) → m.A V K), a.1 = g * (m.z (I 0) * m.J I) → (∀ b, (y b).1 = m.z (I b)) →
      ∀ (L : Type) [CommRing L] [Algebra (m.A V K) L] [IsLocalization.Away a L],
        ((algebraMap (m.A V K) L).comp (eval₂Hom (Subring.inclusion l) y)).Etale := by
  by_cases h : g * (m.z (I 0) * m.J I) = 0
  · refine .of_forall fun _ V K _ a l y e _ L _ _ _ => ?_
    have := IsLocalization.subsingleton (M := .powers a) (S := L) ⟨1, (pow_one a).trans (Subtype.ext (e.trans h))⟩
    exact triv _
  obtain ⟨D, d1, d2, d3, D4_vec_mul_injective⟩ := p_adic_lift_bound m I (right_ne_zero_of_mul h)
  have n := (map_ne_zero_iff _ local_inclusion_map_is_injective_graded_algebra_evaluation_complex).2 h
  let w := fun o : Option m.κ => o.elim (T.ι (g * (m.z (I 0) * m.J I)))⁻¹ fun i => T.ι (m.z i)
  have s := fun o => subset_adjoin (R := algebraic_closure_Q_in_C) (mem_range_self (f := w) o)
  have s1 : ∀ f ∈ adjoin algebraic_closure_Q_in_C (range m.z), T.ι f ∈ adjoin algebraic_closure_Q_in_C (range w) := fun f u => (Subalgebra.mem_comap _
    (IsScalarTower.toAlgHom algebraic_closure_Q_in_C T.R T.Ω) f).1 (adjoin_le (range_subset_iff.2 fun i => (Subalgebra.mem_comap ..).2 (s (some i))) u)
  have all : ∀ (D) (S : Submodule (adjoin algebraic_closure_Q_in_C (range w)) T.Ω), is_derivation_subring_filter_adjoin (RingHom.id _) D → (∀ j, D (T.ι (m.z j)) ∈ S) →
      ∀ o, D (w o) ∈ S := fun D S d z => by
    have q : ∀ f ∈ adjoin algebraic_closure_Q_in_C (range m.z), D (T.ι f) ∈ S := fun f u => by
      induction u using Algebra.adjoin_induction with
      | mem _ u => exact u.elim fun i e => e ▸ z i
      | algebraMap c => exact (derivation_kills_algebra_map d c).symm ▸ zero_mem S
      | add _ _ _ _ u v => rw [map_add, d.1]; exact add_mem u v
      | mul _ _ a b u v =>
        rw [map_mul, d.2, mul_comm (D _)]
        exact add_mem (S.smul_mem ⟨_, s1 _ a⟩ v) (S.smul_mem ⟨_, s1 _ b⟩ u)
    rintro (_ | j)
    · have := d.2 _ _ ▸ (congrArg D (mul_inv_cancel₀ n)).trans d.one_2
      convert S.smul_mem ⟨_, neg_mem (mul_mem (s none) (s none))⟩ (q _ (mul_mem hg (z_mul_J_mem_adjoin m I)))
      refine mul_left_cancel₀ n ((eq_neg_of_add_eq_zero_left this).trans ?_)
      show -(_ * (T.ι _)⁻¹) = _ * (-((T.ι _)⁻¹ * (T.ι _)⁻¹) * _)
      field_simp
    · exact z j
  refine (etale_from_derivations_filter (fun b => T.ι (m.z (I b))) w (fun b => s (some _)) D d1 (fun b => derivation_kills_algebra_map (d1 b)) d2 (fun b o =>
    (Submodule.mem_one.1 (all _ 1 (d1 b) (fun j => (d3 b j).elim fun r u => Submodule.mem_one.2
      ⟨⟨_, mul_mem (s none) (s1 _ (mul_mem hg u.1))⟩, ?_⟩) o)).elim fun a e => e ▸ a.2)
    fun D' d z => all D' ⊥ d (D4_vec_mul_injective D' d z)).mono ?_
  · show (T.ι _)⁻¹ * _ = _
    rw [inv_mul_eq_iff_eq_mul₀ n, map_mul, ← u.2, map_mul _ g, mul_assoc]
  rintro _ u V K rfl a l y e e' L _ _ _
  obtain ⟨β, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := unit_avoidance_subset (IsScalarTower.toAlgHom algebraic_closure_Q_in_C T.R T.Ω) local_inclusion_map_is_injective_graded_algebra_evaluation_complex m.z (A := m.A V K) (vanishing_set_closure _) a (e.trans_ne h) L
  obtain ⟨α, hα⟩ := bounded_factorial_instance (algebraMap algebraic_closure_Q_in_C T.R).injective (T.ring_hom_agreement_on_vanishing_elements V K).subtype fun c => c.2.imp fun _ v => v.2
  rw [e] at card_le_two_pow_T
  exact u _ L _ α β (fun c d v => Subtype.ext ((hα c).symm.trans ((congrArg _ v).trans (hα d)))) bound_iterated (fun c =>
    ⟨fun ⟨d, v⟩ => d.2.elim fun c' t => (algebraMap algebraic_closure_Q_in_C T.R).injective (t.2.trans ((hα d).symm.trans (congrArg _ v))) ▸ t.1,
      fun v => ⟨⟨_, c, v, rfl⟩, (algebraMap algebraic_closure_Q_in_C T.R).injective (hα _)⟩⟩) card_le_two_pow_T
    (fun c => (k_leq_R_bound _).trans (congrArg T.ι ((congrArg Subtype.val (eval₂Hom_C _ _ c)).trans (hα c).symm)))
    fun b => (k_leq_R_bound _).trans (congrArg T.ι ((congrArg Subtype.val (eval₂Hom_X' _ _ b)).trans (e' b)))
theorem exists_integral_transform_to_algebraic_independent : ∃ π : Matrix (Fin (T.n + 1)) m.κ ℤ, ∀ x, x = π.map (Int.cast : ℤ → T.R) *ᵥ m.z →
    (∀ i, x i ∈ adjoin algebraic_closure_Q_in_C (range m.z)) ∧ AlgebraicIndependent algebraic_closure_Q_in_C x ∧ ∀ i, IsIntegral (adjoin algebraic_closure_Q_in_C (range x)) (m.z i) := by
  obtain ⟨r, x, a, b, c⟩ := integral_span_algebraically_independent_basis (k := algebraic_closure_Q_in_C) m.z
  obtain ⟨y, -⟩ := space_nonempty m
  obtain ⟨I, h, -⟩ := m.derivative_injectivity y
  obtain ⟨D, d1, d2, -, D4_vec_mul_injective⟩ := p_adic_lift_bound m I fun e => h (by rw [e, map_zero])
  have i : AlgebraicIndependent algebraic_closure_Q_in_C fun b => m.z (I b) := .of_comp (IsScalarTower.toAlgHom algebraic_closure_Q_in_C T.R T.Ω)
    (alg_indep_from_vanishing D (fun b => (d1 b).integrable_zero_2) fun b => (d1 b).map_submodule_by_linear (derivation_kills_algebra_map (d1 b)) _ fun j => (d2 b j).trans (by
      simp only [pderiv_X, Pi.single_apply]
      split_ifs <;> simp))
  have s : ∀ (S : Subalgebra algebraic_closure_Q_in_C T.R), (∀ j, m.z j ∈ S) → ∀ i, x i ∈ S := fun S u i =>
    (Submodule.span_le (p := S.toSubring.toAddSubgroup.toIntSubmodule)).2 (range_subset_iff.2 u) (a i)
  obtain rfl : r = T.n + 1 := le_antisymm (nat_exp_growth_bound b (s ((Subalgebra.algebraicClosure _ T.R).restrictScalars algebraic_closure_Q_in_C) fun j =>
    secondary_result T.ι local_inclusion_map_is_injective_graded_algebra_evaluation_complex i fun D' d z => D4_vec_mul_injective D' d z j)) (nat_exp_growth_bound i fun j => (c _).isAlgebraic)
  choose π e using fun i => (Submodule.mem_span_range_iff_exists_fun ℤ).1 (a i)
  refine ⟨of π, fun x' e' => ?_⟩
  obtain rfl : x' = x := e'.trans (funext fun i => (Finset.sum_congr rfl fun j _ => (zsmul_eq_mul _ _).symm).trans (e i))
  exact ⟨s _ fun j => subset_adjoin ⟨j, rfl⟩, b, c⟩
theorem root_map_cont_diff {c} (h1 : ∀ I, m.z (I 0) * m.J I ∈ m.A V K) (h2 : ∃ (N : ℕ) (a : (Fin (T.n + 1) → m.κ) → m.A V K),
      m.monomial_two_var c ^ N = ∑ I, (a I).1 * (m.z (I 0) * m.J I)) (h3 : ∀ I (a : m.A V K) (l : T.ring_hom_agreement_on_vanishing_elements V K ≤ m.A V K)
      (y : Fin (T.n + 1) → m.A V K), a.1 = m.monomial_two_var c * (m.z (I 0) * m.J I) → (∀ b, (y b).1 = m.z (I b)) →
      ∀ (L : Type) [CommRing L] [Algebra (m.A V K) L] [IsLocalization.Away a L],
        ((algebraMap (m.A V K) L).comp (eval₂Hom (Subring.inclusion l) y)).Etale)
    (a : m.A V K) (l : T.ring_hom_agreement_on_vanishing_elements V K ≤ m.A V K) (e : a.1 = m.monomial_two_var c) :
    ((algebraMap (m.A V K) (Localization.Away a)).comp (Subring.inclusion l)).Smooth := by
  obtain ⟨N, b, hb⟩ := h2
  refine RingHom.Smooth.ofLocalizationSpanTarget _ (range fun I => algebraMap (m.A V K) _ ⟨_, h1 I⟩)
    (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_span_range_iff_exists_fun.2 ⟨fun I => algebraMap _ _ (b I), ?_⟩)
      ((IsLocalization.Away.algebraMap_isUnit a).pow N)) ?_
  · rw [← map_pow, show a ^ N = ∑ I, b I * ⟨_, h1 I⟩ from Subtype.ext (by simpa [e] using hb), map_sum]
    simp only [map_mul]
  rintro ⟨_, I, rfl⟩
  have := IsLocalization.Away.mul' (Localization.Away a) 
    (Localization.Away (algebraMap (m.A V K) (Localization.Away a) ⟨_, h1 I⟩)) a ⟨_, h1 I⟩
  have := RingHom.Smooth.comp (f := C) (RingHom.smooth_algebraMap.2 inferInstance) ((RingHom.etale_iff_formallyUnramified_and_smooth _).1
    (h3 I (a * ⟨_, h1 I⟩) l (fun b => ⟨_, Subring.subset_closure (.inr ⟨I b, rfl⟩)⟩) (congrArg (· * _) e) (fun _ => rfl)
      (Localization.Away (algebraMap (m.A V K) (Localization.Away a) ⟨_, h1 I⟩)))).2
  rwa [RingHom.comp_assoc, eval₂Hom_comp_C] at this

theorem lift_to_QD : uniform_good_prime_statement := fun T m => by
  have := charZero_of_injective_algebraMap (algebraMap algebraic_closure_Q_in_C T.R).injective
  obtain ⟨π, hπ⟩ := exists_integral_transform_to_algebraic_independent m
  obtain ⟨x1, c0_prime_bound, n0_times_c0_cubed_bound⟩ := hπ _ rfl
  generalize hx : π.map (Int.cast : ℤ → T.R) *ᵥ m.z = x at x1 c0_prime_bound n0_times_c0_cubed_bound
  have := IsIntegrallyClosed.of_equiv c0_prime_bound.aevalEquiv.toRingEquiv
  obtain ⟨s, hs⟩ := algebraic_fixed_point m.z n0_times_c0_cubed_bound
  have s1 : IsIntegral (adjoin algebraic_closure_Q_in_C (range x)) (∑ i, s i • m.z i) := IsIntegral.sum _ fun i _ => (n0_times_c0_cubed_bound i).zsmul _
  have s2 : ∑ i, s i • m.z i ∈ adjoin algebraic_closure_Q_in_C (range m.z) := sum_mem fun i _ => zsmul_mem (subset_adjoin (mem_range_self i)) _
  generalize hy : ∑ i, s i • m.z i = y at hs s1 s2
  let e := c0_prime_bound.mvPolynomialOptionEquivPolynomialAdjoin
  have e1 : ∀ f, Polynomial.aeval y (e f) = aeval (fun o : Option _ => o.elim y x) f :=
    DFunLike.congr_fun (c0_prime_bound.aeval_comp_mvPolynomialOptionEquivPolynomialAdjoin y)
  have e2 : ∀ f ∈ adjoin (adjoin algebraic_closure_Q_in_C (range x)) {y}, f ∈ adjoin algebraic_closure_Q_in_C (range fun o : Option _ => o.elim y x) := fun f u =>
    ((Algebra.adjoin_singleton_eq_range_aeval _ y).le u).elim fun Q v => eta_in_adjoin_extension.2 ⟨e.symm Q, by
      rw [← e1, e.apply_symm_apply]; exact v⟩
  have lo : ∀ q : Polynomial (adjoin algebraic_closure_Q_in_C (range x)), q.degree < (minpoly (adjoin algebraic_closure_Q_in_C (range x)) y).degree →
      Polynomial.aeval y q = 0 → q = 0 := fun q l z =>
    Polynomial.eq_zero_of_dvd_of_degree_lt (minpoly.isIntegrallyClosed_dvd s1 z) l
  have zero_pos_def := fun z => Polynomial.derivative_ne_zero.2 (minpoly.natDegree_pos s1).ne'
    (lo _ (Polynomial.degree_derivative_lt (minpoly.ne_zero s1)) z)
  have D1 := e2 _ (Polynomial.aeval_mem_adjoin_singleton _ y (p := (minpoly (adjoin algebraic_closure_Q_in_C (range x)) y).derivative))
  have le : ∀ o : Option _, o.elim y x ∈ adjoin algebraic_closure_Q_in_C (range m.z) := Option.rec s2 x1
  obtain ⟨S, S1, -, extended_structure_polynomial_ring_hom_triangulation⟩ := c_vertex_element m.z (zero_mem (adjoin algebraic_closure_Q_in_C _))
  obtain ⟨x₀, r₀⟩ := space_nonempty m
  choose! N a a1 a2 using fun c (u : c ∈ m.χ) => integral_dependence_via_adjoin m (z_mul_J_mem_adjoin m) (one_mem _)
    (fun x z => (m.derivative_injectivity x).elim fun I v => (v.1 (z I)).elim) u
  obtain ⟨K₀, kappa_injective, matrix_right_inverse, N₀, n0, matrix_left_inverse⟩ := eventual_property_implies_finite_dim_extension ((((p_prime_in_ring _ m.z ((MulEquiv.irreducible_iff e.symm).2 (minpoly.irreducible s1))
    (fun f => by rw [← e1, minpoly.isIntegrallyClosed_dvd_iff s1, ← map_dvd_iff e, e.apply_symm_apply]) le D1 zero_pos_def
    fun i => e2 _ (hs i)).and ((trace_JAJA m.z (adjoin_le (range_subset_iff.2 le) D1) zero_pos_def).and
      (trace_JAJA m.z (one_mem _) one_ne_zero))).and (extended_structure_polynomial_ring_hom_triangulation.and (eventually_admissic_open_conditions m r₀))).and
    ((((eventually_all_finset m.χ).2 fun c u => eventually_all.2 fun I => (eventually_etale_localization m I (eta_in_adjoin_extension.2 ⟨_, eval_monomial_eq m c⟩)).and
      (adjoin_eventually_lifts (a1 c u I))).and (eventually_all.2 fun I => adjoin_eventually_lifts ((m.full _).1 (m.congruence_vanishing_with_moment_data I)))).and
      ((monic_polynomial_lifts_to_subring _ (minpoly.monic s1)).and (eventually_all.2 fun i => (eval_eq_aeval_int (n0_times_c0_cubed_bound i)).and (adjoin_eventually_lifts (e2 _ (hs i)))))))
  have fr : ∀ {V K}, (S ⊆ adjoin (is_O_at_point V K) (range m.z) ∧ ∀ a ∈ adjoin (is_O_at_point V K) (range m.z), ∃ c ∈ adjoin (is_O_at_point V K) (range m.z),
      a - 0 * c ∈ Submodule.span (is_O_at_point V K) S) → ∀ f, f ∈ m.A V K ↔ f ∈ Submodule.span (is_O_at_point V K) S := fun h f =>
    (vanishing_set_closure _ f).trans ⟨fun u => (h.2 f u).elim fun _ v => by simpa using v.2,
      fun u => (Subalgebra.mem_toSubmodule _).1 ((Submodule.span_le (p := Subalgebra.toSubmodule _)).2 h.1 u)⟩
  have relation_monotone_zero_level : ∀ K, K₀ ≤ K → FiniteDimensional ℚ K → m.filtration_submodule_set K := fun K l f => ⟨f, fun t u => linear_combination_of_evaluations (O := is_O_at_point ⊤ K)
    ⟨exists_pair_ne _, mul_comm, fun {b} n => ⟨⟨b.1⁻¹, trivial, K.inv_mem b.2.2⟩,
      Subtype.ext (mul_inv_cancel₀ fun z => n (Subtype.ext z))⟩⟩ S1 fun f v => (fr (matrix_right_inverse K l).1.2.1 f).1 (u v)⟩
  refine ⟨K₀, π, s, relation_monotone_zero_level _ le_rfl kappa_injective, fun K l f => ⟨relation_monotone_zero_level K l f, ?_⟩⟩
  obtain ⟨N₁, n1, unit_valuation_one_implies_isometry⟩ := div_p_in_V K
  refine ⟨N₀ * N₁, mul_pos n0 n1, fun p hp n V v => ?_⟩
  replace matrix_left_inverse := fun K' (l' : K ≤ K') => matrix_left_inverse p hp (fun d => n (d.mul_right _)) V v K' (l.trans l')
  clear matrix_right_inverse relation_monotone_zero_level extended_structure_polynomial_ring_hom_triangulation
  have g1 : ∀ K', K ≤ K' → ∀ I, m.J I ∈ m.A V K' := fun K' l' I => (vanishing_set_closure _ _).2 ((matrix_left_inverse K' l').2.1.2 I)
  have g2 : ∀ K', K ≤ K' → ∀ c ∈ m.χ, ∃ (N : ℕ) (a : (Fin (T.n + 1) → m.κ) → m.A V K'),
      m.monomial_two_var c ^ N = ∑ I, (a I).1 * (m.z (I 0) * m.J I) := fun K' l' c u =>
    ⟨N c, fun I => ⟨_, (vanishing_set_closure _ _).2 ((matrix_left_inverse K' l').2.1.1 c u I).2⟩, by simpa using a2 c u⟩
  obtain ⟨p1, p2, two_pow_le_ack_three⟩ := (matrix_left_inverse ⊤ le_top).1.1
  replace p2 := p2 _ open_unit_ball_is_maximal.ne_top
  obtain ⟨q_bracket_bound, pm_identity⟩ := (matrix_left_inverse K le_rfl).2.2
  obtain ⟨Q, bad_prime_condition, matrix_auxiliary_linear_relation_existence⟩ := q_bracket_bound _ fun f => (vanishing_set_closure (V := V) (K := K) _ f).2
  refine ⟨⟨v, unit_valuation_one_implies_isometry p hp (fun d => n (d.mul_left _)) V v⟩, ⟨fun t => two_pow_le_ack_three _ open_unit_ball_is_maximal.ne_top ((generator_in_span_modular_pair_constructions m (a := 1)).1 (t.ge trivial)),
    fun {a b} u => (p1 _ open_unit_ball_is_maximal _ ((vanishing_set_closure _ _).1 a.2) _
    ((vanishing_set_closure _ _).1 b.2) ((generator_in_span_modular_pair_constructions m).1 u)).imp (generator_in_span_modular_pair_constructions m).2 (generator_in_span_modular_pair_constructions m).2⟩, fun K' l' c u => root_map_cont_diff m
      (fun I => mul_mem (Subring.subset_closure (.inr ⟨_, rfl⟩)) (g1 K' l' I)) (g2 K' l' c u)
      fun I => ((matrix_left_inverse K' l').2.1.1 c u I).1 V K' rfl, ⟨g1 K le_rfl, g2 K le_rfl⟩, ⟨x₀, ((matrix_left_inverse K le_rfl).1.2.2 V K rfl).1⟩,
    fun K' l' c u I a l y e e' => ((matrix_left_inverse K' l').2.1.1 c u I).1 V K' rfl a l y e e' _,
    ⟨S, S1, fun K' l' f => (fr (matrix_left_inverse K' l').1.2.1 f).trans (scaled_sum_in_span _ S f).symm⟩, ?_⟩
  rw [hx, hy]
  refine ⟨c0_prime_bound, fun i => (pm_identity i).1 _ fun f => (vanishing_set_closure _ f).2, fun D d => ?_⟩
  obtain ⟨j, hj⟩ := bounded_factorial_instance (α := algebraMap (adjoin algebraic_closure_Q_in_C (range x)) T.R) Subtype.val_injective
    (algebraMap (Subring.closure ((T.ring_hom_agreement_on_vanishing_elements V K : Set T.R) ∪ range x)) T.R) fun f => ⟨⟨_, adjoin_le_of_subset ((vanishing_set_closure _ _).1 f.2)⟩, rfl⟩
  have delta_x_expansion_sum : ∀ q, Polynomial.aeval y (Polynomial.map j q) = Polynomial.aeval y q := fun q => by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, show RingHom.comp _ j = _ from RingHom.ext hj, Polynomial.aeval_def]
  have delta_eq_difference : Injective j := fun f g w => Subtype.ext ((hj f).symm.trans ((congrArg _ w).trans (hj g)))
  have h_main_implication : Q.map j = minpoly (adjoin algebraic_closure_Q_in_C (range x)) y := Polynomial.map_injective _ Subtype.val_injective (by
    rw [← bad_prime_condition, Polynomial.map_map, show RingHom.comp _ j = _ from RingHom.ext hj])
  rw [← minpoly.unique' _ y matrix_auxiliary_linear_relation_existence (by rw [← delta_x_expansion_sum, h_main_implication, minpoly.aeval]) fun q w => or_iff_not_imp_left.2 fun z t => z
    ((Polynomial.map_eq_zero_iff delta_eq_difference).1 (lo _ (by
      rwa [← h_main_implication, Polynomial.degree_map_eq_of_injective delta_eq_difference, Polynomial.degree_map_eq_of_injective delta_eq_difference]) ((delta_x_expansion_sum q).trans t))),
    ← delta_x_expansion_sum, ← Polynomial.derivative_map, h_main_implication] at d
  refine ⟨fun t => p2 (d ▸ (generator_in_span_modular_pair_constructions m).1 t), fun i => ?_⟩
  rw [d]
  have u := (pm_identity i).2
  have index_three := fun f (t : f ∈ (T.ring_hom_agreement_on_vanishing_elements V K : Set T.R) ∪ range x) => (adjoin (Subring.closure _) {y}).algebraMap_mem
    ⟨f, Subring.subset_closure t⟩
  generalize _ * m.z i = f at u ⊢
  induction u using Algebra.adjoin_induction with
  | mem _ u =>
    obtain ⟨_ | b, rfl⟩ := u
    exacts [subset_adjoin rfl, index_three _ (.inr ⟨b, rfl⟩)]
  | algebraMap c => exact index_three _ (.inl ⟨c.1, c.2, rfl⟩)
  | add _ _ _ _ u v => exact add_mem u v
  | mul _ _ _ _ u v => exact mul_mem u v

end almost_complex_lattice_automorphic.arithmetic_galois_representation_data.e_base_sequence
